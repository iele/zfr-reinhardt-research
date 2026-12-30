import Verify
import DownwardBarrierCore
import OneExtendibleCliff

/-!
# Team 9-A: Pure-`ZF` Refutation of `L_ω(A)`- / `V_ω(A)`- / `V_α(A)`-Proto-Berkeley,
# Empty-Pass Obstructions, Infinite Aperiodic Orbits, and Countable-Ordinal-Sequence Cliff

Built directly on top of `Verify`, `DownwardCore8A`, and `Cliff1Ext8A`
(zero `sorry`, zero custom axioms, `-DwarningAsError=true`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Exact Textbook Internal Gödel Definability `gDef X` (`Def(X)`) -/

/-- Natural number numerals embedded into `omega V`. -/
def natV : Nat → V
  | 0 => ∅
  | n + 1 => succ (natV n)

theorem natV_mem_omega (n : Nat) : natV (V := V) n ∈ omega V := by
  induction n with
  | zero => exact empty_mem_omega
  | succ k ih => exact succ_mem_omega ih

theorem natV_ord (n : Nat) : Ord (natV (V := V) n) :=
  ord_of_mem_omega (natV_mem_omega n)

theorem natV_lt {m n : Nat} (h : m < n) : natV (V := V) m ∈ natV (V := V) n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [natV, mem_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr rfl

/-- Syntactic size of a `Formula` (preserved by `Formula.mapVar`). -/
def Formula.size : {α : Type} → Formula α → Nat
  | _, .mem _ _ => 1
  | _, .eq _ _ => 1
  | _, .neg a => a.size + 1
  | _, .and a b => a.size + b.size + 1
  | _, .all a => a.size + 1

theorem Formula.size_mapVar {α β : Type} (f : α → β) (φ : Formula α) :
    (φ.mapVar f).size = φ.size := by
  induction φ generalizing β with
  | mem _ _ => rfl
  | eq _ _ => rfl
  | neg a ih => exact congrArg (· + 1) (ih f)
  | and a b iha ihb =>
    change (a.mapVar f).size + (b.mapVar f).size + 1 = a.size + b.size + 1
    rw [iha f, ihb f]
  | all a ih =>
    change (a.mapVar (Option.map f)).size + 1 = a.size + 1
    rw [ih (Option.map f)]

/-- Every meta-level `Formula.sat` is definable (`DP`) in `ZF`. -/
theorem Formula.sat_df {α : Type} (φ : Formula α) :
    ∀ {Γ : Ctx V} {M : Γ.I → V} {v : Γ.I → α → V},
      DT Γ M → (∀ a, DT Γ (fun i => v i a)) →
      DP Γ (fun i => φ.sat (M i) (v i)) := by
  induction φ with
  | mem a b =>
    intro Γ M v _ dv
    exact .mem (dv a) (dv b)
  | eq a b =>
    intro Γ M v _ dv
    exact .eq (dv a) (dv b)
  | neg ψ ih =>
    intro Γ M v dM dv
    exact .neg (ih dM dv)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro Γ M v dM dv
    exact .and (ih₁ dM dv) (ih₂ dM dv)
  | all ψ ih =>
    intro Γ M v dM dv
    apply DP.all
    apply DP.imp (.mem DT.last dM.old)
    refine ih (Γ := Γ.more) (M := fun i => M i.1) (v := fun i o => extendEnv (v i.1) i.2 o) dM.old ?_
    intro o
    cases o with
    | none => exact DT.last
    | some a => exact (dv a).old

/-- Ambient set of all finite-arity relations `op k R` (`k ∈ ω`, `R ⊆ funcs k X`). -/
def relSpace (X : V) : V :=
  un (repl (omega V) (fun k => repl (pow (funcs k X)) (fun R => op k R)))

theorem relSpace_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => relSpace (u i)) := by
  unfold relSpace
  definable

theorem mem_relSpace {X k R : V} (hk : k ∈ omega V) (hR : R ⊆ funcs k X) :
    op k R ∈ relSpace X := by
  unfold relSpace
  rw [mem_un]
  refine ⟨repl (pow (funcs k X)) (fun R' => op k R'), ?_, ?_⟩
  · exact (mem_repl (by definable)).mpr ⟨k, hk, rfl⟩
  · exact (mem_repl (by definable)).mpr ⟨R, mem_pow.mpr hR, rfl⟩

/-- Atomic first-order relations on `X`: equality, membership, and parameter equality `s(i) = a`. -/
def gDefBase (X : V) : V :=
  sep (relSpace X) (fun pair =>
    ∃ k, k ∈ omega V ∧
      ((∃ i j, i ∈ k ∧ j ∈ k ∧
          pair = op k (sep (funcs k X) (fun s => app s i = app s j))) ∨
       (∃ i j, i ∈ k ∧ j ∈ k ∧
          pair = op k (sep (funcs k X) (fun s => app s i ∈ app s j))) ∨
       (∃ i a, i ∈ k ∧ a ∈ X ∧
          pair = op k (sep (funcs k X) (fun s => app s i = a)))))

theorem gDefBase_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => gDefBase (u i)) := by
  unfold gDefBase
  definable

/-- One inductive closure step for first-order relations: complement, intersection, projection. -/
def gDefStep (X S : V) : V :=
  bin S (sep (relSpace X) (fun pair =>
    ∃ k, k ∈ omega V ∧
      ((∃ R, op k R ∈ S ∧ pair = op k (diff (funcs k X) R)) ∨
       (∃ R₁ R₂, op k R₁ ∈ S ∧ op k R₂ ∈ S ∧ pair = op k (cap R₁ R₂)) ∨
       (∃ R, op (succ k) R ∈ S ∧
          pair = op k (sep (funcs k X) (fun s =>
            ∃ x, x ∈ X ∧ bin s (up (op k x) (op k x)) ∈ R))))))

theorem gDefStep_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => gDefStep (u i) (v i)) := by
  unfold gDefStep
  definable

/-- All finite-arity first-order definable relations over `(X, ∈)` with parameters in `X`. -/
def gDefAll (X : V) : V :=
  un (repl (omega V) (fun m => app (omegaRec (gDefBase X) (gDefStep X)) m))

theorem gDefAll_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => gDefAll (u i)) := by
  unfold gDefAll
  apply un_df
  apply repl_df (DT.par _)
  apply app_df
  · apply omegaRec_df (gDefBase_df du.old)
    exact gDefStep_df du.old.old DT.last
  · exact DT.last

/-- Textbook internal Gödel `Def(X)`: all subsets of `X` first-order definable over `(X, ∈)`
with parameters from `X`. -/
def gDef (X : V) : V :=
  sep (pow X) (fun Y =>
    ∃ R, op (succ ∅) R ∈ gDefAll X ∧
      Y = sep X (fun x => up (op ∅ x) (op ∅ x) ∈ R))

theorem gDef_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => gDef (u i)) := by
  unfold gDef
  definable

theorem gDef_sub_pow (X : V) : gDef X ⊆ pow X :=
  fun _ h => ((mem_sep (by definable)).mp h).1

private theorem gDefStage_mono (X : V) :
    ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ⊆ n →
      app (omegaRec (gDefBase X) (gDefStep X)) m ⊆
      app (omegaRec (gDefBase X) (gDefStep X)) n := by
  have dstep : T₁ (gDefStep X) := by definable
  intro m hm
  refine omega_induction
    (fun n => m ⊆ n →
      app (omegaRec (gDefBase X) (gDefStep X)) m ⊆
      app (omegaRec (gDefBase X) (gDefStep X)) n)
    (by definable) ?_ ?_
  · intro hsub
    have hm0 : m = ∅ := ext fun z => ⟨fun hz => hsub z hz, fun hz => (not_mem_empty z hz).elim⟩
    rw [hm0]; exact fun _ h => h
  · intro n hn ih hsub
    rcases ((ord_of_mem_omega hm).subset_iff (ord_of_mem_omega hn).succ).mp hsub with hlt | rfl
    · have hle : m ⊆ n := by
        rcases mem_succ.mp hlt with hmn | rfl
        · exact (ord_of_mem_omega hn).mem_subset hmn
        · exact fun _ h => h
      intro z hz
      rw [omegaRec_succ dstep hn, gDefStep]
      exact mem_bin.mpr (.inl (ih hle z hz))
    · exact fun _ h => h

private theorem gDefStage_sub_all {X m z : V} (hm : m ∈ omega V)
    (hz : z ∈ app (omegaRec (gDefBase X) (gDefStep X)) m) : z ∈ gDefAll X := by
  unfold gDefAll
  rw [mem_un]
  exact ⟨app (omegaRec (gDefBase X) (gDefStep X)) m,
    (mem_repl (by definable)).mpr ⟨m, hm, rfl⟩, hz⟩

private theorem mem_gDefAll_iff {X z : V} :
    z ∈ gDefAll X ↔ ∃ m, m ∈ omega V ∧ z ∈ app (omegaRec (gDefBase X) (gDefStep X)) m := by
  unfold gDefAll
  rw [mem_un]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨m, hm, rfl⟩ := (mem_repl (by definable)).mp hw
    exact ⟨m, hm, hzw⟩
  · rintro ⟨m, hm, hzm⟩
    exact ⟨_, (mem_repl (by definable)).mpr ⟨m, hm, rfl⟩, hzm⟩

theorem gDefAll_of_base {X z : V} (hz : z ∈ gDefBase X) : z ∈ gDefAll X := by
  have dstep : T₁ (gDefStep X) := by definable
  exact gDefStage_sub_all empty_mem_omega (by rw [omegaRec_zero dstep]; exact hz)

theorem gDefAll_eq_rel {X k i j : V} (hk : k ∈ omega V) (hi : i ∈ k) (hj : j ∈ k) :
    op k (sep (funcs k X) (fun s => app s i = app s j)) ∈ gDefAll X := by
  apply gDefAll_of_base
  refine (mem_sep (by definable)).mpr ⟨mem_relSpace hk fun _ h => ((mem_sep (by definable)).mp h).1, ?_⟩
  exact ⟨k, hk, .inl ⟨i, j, hi, hj, rfl⟩⟩

theorem gDefAll_mem_rel {X k i j : V} (hk : k ∈ omega V) (hi : i ∈ k) (hj : j ∈ k) :
    op k (sep (funcs k X) (fun s => app s i ∈ app s j)) ∈ gDefAll X := by
  apply gDefAll_of_base
  refine (mem_sep (by definable)).mpr ⟨mem_relSpace hk fun _ h => ((mem_sep (by definable)).mp h).1, ?_⟩
  exact ⟨k, hk, .inr (.inl ⟨i, j, hi, hj, rfl⟩)⟩

theorem gDefAll_param_rel {X k i a : V} (hk : k ∈ omega V) (hi : i ∈ k) (ha : a ∈ X) :
    op k (sep (funcs k X) (fun s => app s i = a)) ∈ gDefAll X := by
  apply gDefAll_of_base
  refine (mem_sep (by definable)).mpr ⟨mem_relSpace hk fun _ h => ((mem_sep (by definable)).mp h).1, ?_⟩
  exact ⟨k, hk, .inr (.inr ⟨i, a, hi, ha, rfl⟩)⟩

theorem gDefAll_compl {X k R : V} (hk : k ∈ omega V) (hR : op k R ∈ gDefAll X) :
    op k (diff (funcs k X) R) ∈ gDefAll X := by
  have dstep : T₁ (gDefStep X) := by definable
  obtain ⟨m, hm, hmR⟩ := mem_gDefAll_iff.mp hR
  apply gDefStage_sub_all (succ_mem_omega hm)
  rw [omegaRec_succ dstep hm, gDefStep, mem_bin]
  refine .inr ((mem_sep (by definable)).mpr ⟨mem_relSpace hk fun _ h => (mem_diff.mp h).1, ?_⟩)
  exact ⟨k, hk, .inl ⟨R, hmR, rfl⟩⟩

theorem gDefAll_cap {X k R₁ R₂ : V} (hk : k ∈ omega V)
    (h1 : op k R₁ ∈ gDefAll X) (h2 : op k R₂ ∈ gDefAll X) :
    op k (cap R₁ R₂) ∈ gDefAll X := by
  have dstep : T₁ (gDefStep X) := by definable
  obtain ⟨m₁, hm₁, hR₁⟩ := mem_gDefAll_iff.mp h1
  obtain ⟨m₂, hm₂, hR₂⟩ := mem_gDefAll_iff.mp h2
  let m := bin m₁ m₂
  have hm : m ∈ omega V := by
    dsimp only [m]
    rcases (ord_of_mem_omega hm₁).trichotomy (ord_of_mem_omega hm₂) with hlt | rfl | hgt
    · have : bin m₁ m₂ = m₂ := ext fun z => by
        rw [mem_bin]
        exact ⟨fun hz => hz.elim (fun h => (ord_of_mem_omega hm₂).mem_trans hlt h) id, Or.inr⟩
      rw [this]; exact hm₂
    · have : bin m₁ m₁ = m₁ := ext fun z => by rw [mem_bin, or_self]
      rw [this]; exact hm₁
    · have : bin m₁ m₂ = m₁ := ext fun z => by
        rw [mem_bin]
        exact ⟨fun hz => hz.elim id (fun h => (ord_of_mem_omega hm₁).mem_trans hgt h), Or.inl⟩
      rw [this]; exact hm₁
  have h1m : op k R₁ ∈ app (omegaRec (gDefBase X) (gDefStep X)) m :=
    gDefStage_mono X m₁ hm₁ m hm (fun _ h => mem_bin.mpr (.inl h)) _ hR₁
  have h2m : op k R₂ ∈ app (omegaRec (gDefBase X) (gDefStep X)) m :=
    gDefStage_mono X m₂ hm₂ m hm (fun _ h => mem_bin.mpr (.inr h)) _ hR₂
  have hR1sub : R₁ ⊆ funcs k X := by
    have hsub : ∀ n, n ∈ omega V → app (omegaRec (gDefBase X) (gDefStep X)) n ⊆ relSpace X := by
      refine omega_induction _ (by definable) ?_ ?_
      · rw [omegaRec_zero dstep]; exact fun _ h => ((mem_sep (by definable)).mp h).1
      · intro n hn ih z hz
        rw [omegaRec_succ dstep hn, gDefStep, mem_bin] at hz
        rcases hz with hz | hz
        · exact ih z hz
        · exact ((mem_sep (by definable)).mp hz).1
    have hrel := hsub m₁ hm₁ _ hR₁
    unfold relSpace at hrel
    rw [mem_un] at hrel
    obtain ⟨w, hw, hzw⟩ := hrel
    obtain ⟨k', _, rfl⟩ := (mem_repl (by definable)).mp hw
    obtain ⟨R', hR', heq⟩ := (mem_repl (by definable)).mp hzw
    obtain ⟨rfl, rfl⟩ := op_inj heq
    exact mem_pow.mp hR'
  apply gDefStage_sub_all (succ_mem_omega hm)
  rw [omegaRec_succ dstep hm, gDefStep, mem_bin]
  refine .inr ((mem_sep (by definable)).mpr
    ⟨mem_relSpace hk fun z hz => hR1sub z (mem_cap.mp hz).1, ?_⟩)
  exact ⟨k, hk, .inr (.inl ⟨R₁, R₂, h1m, h2m, rfl⟩)⟩

theorem gDefAll_ex {X k R : V} (hk : k ∈ omega V) (hR : op (succ k) R ∈ gDefAll X) :
    op k (sep (funcs k X) (fun s => ∃ x, x ∈ X ∧ bin s (up (op k x) (op k x)) ∈ R)) ∈ gDefAll X := by
  have dstep : T₁ (gDefStep X) := by definable
  obtain ⟨m, hm, hmR⟩ := mem_gDefAll_iff.mp hR
  apply gDefStage_sub_all (succ_mem_omega hm)
  rw [omegaRec_succ dstep hm, gDefStep, mem_bin]
  refine .inr ((mem_sep (by definable)).mpr
    ⟨mem_relSpace hk fun _ h => ((mem_sep (by definable)).mp h).1, ?_⟩)
  exact ⟨k, hk, .inr (.inr ⟨R, hmR, rfl⟩)⟩

/-- Extending a function `s : k → X` at `k ∉ k` with value `x ∈ X`. -/
theorem isFun_ext_succ {X k s x : V} (hs : IsFun s k X) (hx : x ∈ X) :
    IsFun (bin s (up (op k x) (op k x))) (succ k) X ∧
    (∀ i, i ∈ k → app (bin s (up (op k x) (op k x))) i = app s i) ∧
    app (bin s (up (op k x) (op k x))) k = x := by
  let g : V → V := fun a => ifSet (a = k) x (app s a)
  have dg : T₁ g := by unfold g; definable
  have hgr : bin s (up (op k x) (op k x)) = graph (succ k) g := by
    apply ext; intro z
    rw [mem_bin, mem_up, mem_graph dg]
    constructor
    · intro hz
      rcases hz with hzs | hzu
      · obtain ⟨a, ha, rfl⟩ := hs.mem.mp hzs
        have hne : a ≠ k := fun h => mem_not_self k (h ▸ ha)
        exact ⟨a, mem_succ.mpr (.inl ha), by dsimp only [g]; rw [ifSet_neg hne]⟩
      · rcases hzu with rfl | rfl <;>
          exact ⟨k, self_mem_succ k, by dsimp only [g]; rw [ifSet_pos rfl]⟩
    · rintro ⟨a, ha, rfl⟩
      rcases mem_succ.mp ha with hak | rfl
      · have hne : a ≠ k := fun h => mem_not_self k (h ▸ hak)
        dsimp only [g]; rw [ifSet_neg hne]
        exact .inl (hs.op_mem.mpr ⟨hak, rfl⟩)
      · dsimp only [g]; rw [ifSet_pos rfl]
        exact .inr (.inl rfl)
  have hfun : IsFun (graph (succ k) g) (succ k) X := isFun_graph dg fun a ha => by
    rcases mem_succ.mp ha with hak | rfl
    · have hne : a ≠ k := fun h => mem_not_self k (h ▸ hak)
      dsimp only [g]; rw [ifSet_neg hne]; exact hs.app hak
    · dsimp only [g]; rw [ifSet_pos rfl]; exact hx
  rw [hgr]
  refine ⟨hfun, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ k := fun h => mem_not_self k (h ▸ hi)
    rw [app_graph dg (mem_succ.mpr (.inl hi))]
    dsimp only [g]; rw [ifSet_neg hne]
  · rw [app_graph dg (self_mem_succ k)]
    dsimp only [g]; rw [ifSet_pos rfl]

/-- Substituting a parameter `a ∈ X` into the last coordinate `k` of a `(k+1)`-ary relation in `gDefAll X`. -/
theorem gDefAll_subst_last {X k R a : V} (hk : k ∈ omega V) (ha : a ∈ X)
    (hR : op (succ k) R ∈ gDefAll X) :
    op k (sep (funcs k X) (fun s => bin s (up (op k a) (op k a)) ∈ R)) ∈ gDefAll X := by
  have hpar := gDefAll_param_rel (succ_mem_omega hk) (self_mem_succ k) ha
  have hcap := gDefAll_cap (succ_mem_omega hk) hR hpar
  have hex := gDefAll_ex hk hcap
  have heq : sep (funcs k X)
      (fun s => ∃ x, x ∈ X ∧ bin s (up (op k x) (op k x)) ∈
        cap R (sep (funcs (succ k) X) (fun s' => app s' k = a))) =
      sep (funcs k X) (fun s => bin s (up (op k a) (op k a)) ∈ R) := by
    apply ext; intro s
    rw [mem_sep (by definable), mem_sep (by definable)]
    constructor
    · rintro ⟨hs, x, hx, hmem⟩
      obtain ⟨h1, h2⟩ := mem_cap.mp hmem
      have hxe : app (bin s (up (op k x) (op k x))) k = a := ((mem_sep (by definable)).mp h2).2
      have hxk : app (bin s (up (op k x) (op k x))) k = x := (isFun_ext_succ (mem_funcs.mp hs) hx).2.2
      have hxa : x = a := hxk.symm.trans hxe
      exact ⟨hs, hxa ▸ h1⟩
    · rintro ⟨hs, h1⟩
      have hext := isFun_ext_succ (mem_funcs.mp hs) ha
      refine ⟨hs, a, ha, mem_cap.mpr ⟨h1, (mem_sep (by definable)).mpr ⟨mem_funcs.mpr hext.1, hext.2.2⟩⟩⟩
  exact heq ▸ hex

private theorem sat_app_d1 (X : V) {k : Nat} (φ : Formula (Fin k)) :
    D₁ (fun s => φ.sat X (fun i => app s (natV i.1))) :=
  fun {_ _} du => Formula.sat_df φ (DT.par X) (fun j => app_df du (DT.par (natV j.1)))

private theorem gDefAll_meta_formula_aux (X : V) :
    ∀ (N : Nat) {k : Nat} (φ : Formula (Fin k)), φ.size ≤ N →
      op (natV k) (sep (funcs (natV k) X) (fun s => φ.sat X (fun i => app s (natV i.1)))) ∈ gDefAll X := by
  intro N
  induction N with
  | zero =>
    intro k φ hle
    cases φ <;> simp [Formula.size] at hle
  | succ n ih =>
    intro k φ hle
    cases φ with
    | mem a b =>
      exact gDefAll_mem_rel (natV_mem_omega k) (natV_lt a.2) (natV_lt b.2)
    | eq a b =>
      exact gDefAll_eq_rel (natV_mem_omega k) (natV_lt a.2) (natV_lt b.2)
    | neg ψ =>
      have hψ := ih ψ (by simp [Formula.size] at hle; omega)
      have hcompl := gDefAll_compl (natV_mem_omega k) hψ
      have d1 : D₁ (fun s => ψ.sat X (fun i => app s (natV i.1))) := sat_app_d1 X ψ
      have d2 : D₁ (fun s => (Formula.neg ψ).sat X (fun i => app s (natV i.1))) :=
        fun du => DP.neg (d1 du)
      have heq : diff (funcs (natV k) X)
          (sep (funcs (natV k) X) (fun s => ψ.sat X (fun i => app s (natV i.1)))) =
          sep (funcs (natV k) X) (fun s => (Formula.neg ψ).sat X (fun i => app s (natV i.1))) := by
        apply ext; intro s
        rw [mem_diff, mem_sep d1, mem_sep d2]
        exact ⟨fun ⟨hs, hn⟩ => ⟨hs, fun h => hn ⟨hs, h⟩⟩, fun ⟨hs, hn⟩ => ⟨hs, fun ⟨_, h⟩ => hn h⟩⟩
      exact heq ▸ hcompl
    | and ψ₁ ψ₂ =>
      have h1 := ih ψ₁ (by simp [Formula.size] at hle; omega)
      have h2 := ih ψ₂ (by simp [Formula.size] at hle; omega)
      have hcap := gDefAll_cap (natV_mem_omega k) h1 h2
      have d1 : D₁ (fun s => ψ₁.sat X (fun i => app s (natV i.1))) := sat_app_d1 X ψ₁
      have d2 : D₁ (fun s => ψ₂.sat X (fun i => app s (natV i.1))) := sat_app_d1 X ψ₂
      have d12 : D₁ (fun s => (ψ₁.and ψ₂).sat X (fun i => app s (natV i.1))) :=
        fun du => DP.and (d1 du) (d2 du)
      have heq : cap
          (sep (funcs (natV k) X) (fun s => ψ₁.sat X (fun i => app s (natV i.1))))
          (sep (funcs (natV k) X) (fun s => ψ₂.sat X (fun i => app s (natV i.1)))) =
          sep (funcs (natV k) X) (fun s => (ψ₁.and ψ₂).sat X (fun i => app s (natV i.1))) := by
        apply ext; intro s
        rw [mem_cap, mem_sep d1, mem_sep d2, mem_sep d12]
        exact ⟨fun ⟨⟨hs, ha⟩, ⟨_, hb⟩⟩ => ⟨hs, ha, hb⟩, fun ⟨hs, ha, hb⟩ => ⟨⟨hs, ha⟩, ⟨hs, hb⟩⟩⟩
      exact heq ▸ hcap
    | all ψ =>
      let emb : Option (Fin k) → Fin (k + 1) := fun o => match o with
        | none => ⟨k, Nat.lt_succ_self k⟩
        | some i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let ψ' : Formula (Fin (k + 1)) := ψ.mapVar emb
      have hsz : ψ'.size ≤ n := by
        dsimp only [ψ']; rw [Formula.size_mapVar]; simp [Formula.size] at hle; omega
      have hψ' := ih ψ' hsz
      have hneg := gDefAll_compl (natV_mem_omega (k + 1)) hψ'
      have hex := gDefAll_ex (natV_mem_omega k) hneg
      have hall := gDefAll_compl (natV_mem_omega k) hex
      have dψ' : D₁ (fun s => ψ'.sat X (fun i => app s (natV i.1))) := sat_app_d1 X ψ'
      have dall : D₁ (fun s => (Formula.all ψ).sat X (fun i => app s (natV i.1))) := sat_app_d1 X (Formula.all ψ)
      have heq : diff (funcs (natV k) X)
          (sep (funcs (natV k) X) (fun s => ∃ x, x ∈ X ∧ bin s (up (op (natV k) x) (op (natV k) x)) ∈
            diff (funcs (natV (k + 1)) X)
              (sep (funcs (natV (k + 1)) X) (fun s' => ψ'.sat X (fun i => app s' (natV i.1)))))) =
          sep (funcs (natV k) X) (fun s => (Formula.all ψ).sat X (fun i => app s (natV i.1))) := by
        apply ext; intro s
        rw [mem_diff, mem_sep (by definable), mem_sep dall]
        constructor
        · rintro ⟨hs, hnot⟩
          refine ⟨hs, ?_⟩
          intro x hx
          apply Classical.byContradiction
          intro hnsat
          apply hnot
          refine ⟨hs, x, hx, ?_⟩
          have hext := isFun_ext_succ (mem_funcs.mp hs) hx
          rw [mem_diff, mem_sep dψ']
          refine ⟨mem_funcs.mpr hext.1, fun ⟨_, hsat⟩ => hnsat ?_⟩
          have hmv := (Formula.sat_mapVar emb ψ (fun i => app (bin s (up (op (natV k) x) (op (natV k) x))) (natV i.1))).mp hsat
          have hfun : (fun o : Option (Fin k) =>
              app (bin s (up (op (natV k) x) (op (natV k) x))) (natV (emb o).1)) =
              extendEnv (fun i => app s (natV i.1)) x := by
            funext o; cases o with
            | none => exact hext.2.2
            | some i => exact hext.2.1 (natV i.1) (natV_lt i.2)
          exact hfun ▸ hmv
        · rintro ⟨hs, hsat⟩
          refine ⟨hs, ?_⟩
          rintro ⟨_, x, hx, hmem⟩
          have hext := isFun_ext_succ (mem_funcs.mp hs) hx
          rw [mem_diff, mem_sep dψ'] at hmem
          apply hmem.2
          refine ⟨mem_funcs.mpr hext.1, ?_⟩
          have hfun : (fun o : Option (Fin k) =>
              app (bin s (up (op (natV k) x) (op (natV k) x))) (natV (emb o).1)) =
              extendEnv (fun i => app s (natV i.1)) x := by
            funext o; cases o with
            | none => exact hext.2.2
            | some i => exact hext.2.1 (natV i.1) (natV_lt i.2)
          exact (Formula.sat_mapVar emb ψ _).mpr (hfun.symm ▸ hsat x hx)
      exact heq ▸ hall

/-- **Meta-Level Completeness of `gDef X` (Non-Degeneracy Audit):**
For EVERY meta-level first-order formula `φ : Formula (Option (Fin m))` and EVERY parameter
tuple `v : Fin m → V` inside `X`, the definable subset `{z ∈ X | (X, ∈) ⊨ φ(z, v)}` belongs
to `gDef X`! -/
theorem gDef_meta_formula_sep (X : V) {m : Nat} (φ : Formula (Option (Fin m)))
    (v : Fin m → V) (hv : ∀ i, v i ∈ X) :
    sep X (fun z => φ.sat X (extendEnv v z)) ∈ gDef X := by
  let idx : Option (Fin m) → Fin (m + 1) := fun o => match o with
    | none => ⟨0, Nat.zero_lt_succ m⟩
    | some i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  let φ' : Formula (Fin (m + 1)) := φ.mapVar idx
  let vAt : Nat → V := fun n => if h : n < m then v ⟨n, h⟩ else ∅
  have hbase := gDefAll_meta_formula_aux X φ'.size φ' (Nat.le_refl _)
  have dSplit : ∀ (r : Nat), D₁ (fun s => φ'.sat X (fun j : Fin (m + 1) =>
      if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1))) := fun r {_ _} du =>
    Formula.sat_df φ' (DT.par X) (fun j => by
      by_cases hj : j.1 < r + 1
      · simp only [hj, ite_true]; exact app_df du (DT.par (natV j.1))
      · simp only [hj, ite_false]; exact DT.par (vAt (j.1 - 1)))
  have hsub : ∀ (r : Nat) (hr : r ≤ m),
      op (natV (r + 1)) (sep (funcs (natV (r + 1)) X) (fun s =>
        φ'.sat X (fun j : Fin (m + 1) =>
          if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)))) ∈ gDefAll X := by
    intro r hr
    suffices hdown : ∀ (d : Nat) (r : Nat) (hdr : r + d = m),
        op (natV (r + 1)) (sep (funcs (natV (r + 1)) X) (fun s =>
          φ'.sat X (fun j : Fin (m + 1) =>
            if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)))) ∈ gDefAll X by
      exact hdown (m - r) r (by omega)
    intro d
    induction d with
    | zero =>
      intro r hdr
      have hrm : r = m := by omega
      subst hrm
      have heq : sep (funcs (natV (r + 1)) X) (fun s => φ'.sat X (fun j => app s (natV j.1))) =
          sep (funcs (natV (r + 1)) X) (fun s =>
            φ'.sat X (fun j : Fin (r + 1) =>
              if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1))) := by
        apply ext; intro s
        rw [mem_sep (sat_app_d1 X φ'), mem_sep (dSplit r)]
        refine ⟨fun ⟨hs, h⟩ => ⟨hs, ?_⟩, fun ⟨hs, h⟩ => ⟨hs, ?_⟩⟩
        · have hf : (fun j : Fin (r + 1) => if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)) =
              (fun j => app s (natV j.1)) := by funext j; simp only [j.2, ite_true]
          exact hf.symm ▸ h
        · have hf : (fun j : Fin (r + 1) => if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)) =
              (fun j => app s (natV j.1)) := by funext j; simp only [j.2, ite_true]
          exact hf ▸ h
      exact heq ▸ hbase
    | succ d' ihd =>
      intro r hdr
      have hih := ihd (r + 1) (by omega)
      have hvr : v ⟨r, by omega⟩ ∈ X := hv ⟨r, by omega⟩
      have hst := gDefAll_subst_last (natV_mem_omega (r + 1)) hvr hih
      have d1 : D₁ (fun s => φ'.sat X (fun j : Fin (m + 1) =>
          if j.1 < r + 1 + 1 then app s (natV j.1) else vAt (j.1 - 1))) := dSplit (r + 1)
      have d2 : D₁ (fun s => φ'.sat X (fun j : Fin (m + 1) =>
          if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1))) := dSplit r
      have heq : sep (funcs (natV (r + 1)) X)
          (fun s => bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
            (op (natV (r + 1)) (v ⟨r, by omega⟩))) ∈
            sep (funcs (natV (r + 1 + 1)) X) (fun s' =>
              φ'.sat X (fun j : Fin (m + 1) =>
                if j.1 < r + 1 + 1 then app s' (natV j.1) else vAt (j.1 - 1)))) =
          sep (funcs (natV (r + 1)) X) (fun s =>
            φ'.sat X (fun j : Fin (m + 1) =>
              if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1))) := by
        apply ext; intro s
        have dout : D₁ (fun s => bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
            (op (natV (r + 1)) (v ⟨r, by omega⟩))) ∈
            sep (funcs (natV (r + 1 + 1)) X) (fun s' =>
              φ'.sat X (fun j : Fin (m + 1) =>
                if j.1 < r + 1 + 1 then app s' (natV j.1) else vAt (j.1 - 1)))) :=
          fun du => DP.mem (by definable) (DT.par _)
        have hLHS : s ∈ sep (funcs (natV (r + 1)) X)
            (fun s => bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
              (op (natV (r + 1)) (v ⟨r, by omega⟩))) ∈
              sep (funcs (natV (r + 1 + 1)) X) (fun s' =>
                φ'.sat X (fun j : Fin (m + 1) =>
                  if j.1 < r + 1 + 1 then app s' (natV j.1) else vAt (j.1 - 1)))) ↔
            s ∈ funcs (natV (r + 1)) X ∧ bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
              (op (natV (r + 1)) (v ⟨r, by omega⟩))) ∈
              sep (funcs (natV (r + 1 + 1)) X) (fun s' =>
                φ'.sat X (fun j : Fin (m + 1) =>
                  if j.1 < r + 1 + 1 then app s' (natV j.1) else vAt (j.1 - 1))) :=
          mem_sep dout
        have hRHS : s ∈ sep (funcs (natV (r + 1)) X) (fun s =>
            φ'.sat X (fun j : Fin (m + 1) =>
              if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1))) ↔
            s ∈ funcs (natV (r + 1)) X ∧ φ'.sat X (fun j : Fin (m + 1) =>
              if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)) :=
          mem_sep d2
        rw [hLHS, hRHS]
        constructor
        · rintro ⟨hs, hmem⟩
          have hext := isFun_ext_succ (mem_funcs.mp hs) hvr
          have hsat := ((mem_sep d1).mp hmem).2
          refine ⟨hs, ?_⟩
          have hf : (fun j : Fin (m + 1) =>
              if j.1 < r + 1 + 1 then
                app (bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
                  (op (natV (r + 1)) (v ⟨r, by omega⟩)))) (natV j.1)
              else vAt (j.1 - 1)) =
              (fun j : Fin (m + 1) =>
                if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)) := by
            funext j
            by_cases hj1 : j.1 < r + 1
            · have hj2 : j.1 < r + 1 + 1 := by omega
              simp only [hj1, hj2, ite_true]
              exact hext.2.1 (natV j.1) (natV_lt hj1)
            · by_cases hj2 : j.1 < r + 1 + 1
              · have hjeq : j.1 = r + 1 := by omega
                simp only [hj1, hj2, ite_true, ite_false]
                have hlt : j.1 - 1 < m := by omega
                have hsub1 : j.1 - 1 = r := by omega
                dsimp only [vAt]
                simp only [hlt, dite_true]
                have hfeq : (⟨j.1 - 1, hlt⟩ : Fin m) = ⟨r, by omega⟩ := Fin.ext hsub1
                rw [hfeq, hjeq]
                exact hext.2.2
              · simp only [hj1, hj2, ite_false]
          exact hf ▸ hsat
        · rintro ⟨hs, hsat⟩
          have hext := isFun_ext_succ (mem_funcs.mp hs) hvr
          refine ⟨hs, (mem_sep d1).mpr ⟨mem_funcs.mpr hext.1, ?_⟩⟩
          have hf : (fun j : Fin (m + 1) =>
              if j.1 < r + 1 + 1 then
                app (bin s (up (op (natV (r + 1)) (v ⟨r, by omega⟩))
                  (op (natV (r + 1)) (v ⟨r, by omega⟩)))) (natV j.1)
              else vAt (j.1 - 1)) =
              (fun j : Fin (m + 1) =>
                if j.1 < r + 1 then app s (natV j.1) else vAt (j.1 - 1)) := by
            funext j
            by_cases hj1 : j.1 < r + 1
            · have hj2 : j.1 < r + 1 + 1 := by omega
              simp only [hj1, hj2, ite_true]
              exact hext.2.1 (natV j.1) (natV_lt hj1)
            · by_cases hj2 : j.1 < r + 1 + 1
              · have hjeq : j.1 = r + 1 := by omega
                simp only [hj1, hj2, ite_true, ite_false]
                have hlt : j.1 - 1 < m := by omega
                have hsub1 : j.1 - 1 = r := by omega
                dsimp only [vAt]
                simp only [hlt, dite_true]
                have hfeq : (⟨j.1 - 1, hlt⟩ : Fin m) = ⟨r, by omega⟩ := Fin.ext hsub1
                rw [hfeq, hjeq]
                exact hext.2.2
              · simp only [hj1, hj2, ite_false]
          exact hf.symm ▸ hsat
      exact heq ▸ hst
  have h0 := hsub 0 (Nat.zero_le m)
  let R := sep (funcs (natV 1) X) (fun s =>
    φ'.sat X (fun j : Fin (m + 1) =>
      if j.1 < 1 then app s (natV j.1) else vAt (j.1 - 1)))
  have dφ : D₁ (fun z => φ.sat X (extendEnv v z)) := fun du =>
    Formula.sat_df φ (DT.par X) (fun o => by
      cases o with
      | none => exact du
      | some i => exact DT.par (v i))
  have dR : D₁ (fun s => φ'.sat X (fun j : Fin (m + 1) =>
      if j.1 < 1 then app s (natV j.1) else vAt (j.1 - 1))) := dSplit 0
  have hfun0 : IsFun (∅ : V) ∅ X := by
    have hgr0 : (∅ : V) = graph ∅ (fun x : V => x) := ext fun w => by
      rw [mem_graph (by definable)]
      exact ⟨fun h => (not_mem_empty _ h).elim, fun ⟨a, ha, _⟩ => (not_mem_empty _ ha).elim⟩
    exact Eq.subst (motive := fun y => IsFun y ∅ X) hgr0.symm
      (isFun_graph (f := fun x : V => x) (by definable) (fun _ h => (not_mem_empty _ h).elim))
  refine (mem_sep (by definable)).mpr
    ⟨mem_pow.mpr (fun _ hz => ((mem_sep dφ).mp hz).1), R, h0, ?_⟩
  apply ext; intro z
  rw [mem_sep dφ, mem_sep (by definable)]
  constructor
  · rintro ⟨hz, hsat⟩
    refine ⟨hz, ?_⟩
    have hext := isFun_ext_succ hfun0 hz
    have hbin : bin (∅ : V) (up (op ∅ z) (op ∅ z)) = up (op ∅ z) (op ∅ z) := ext fun w => by
      rw [mem_bin]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty _ h0).elim) id, Or.inr⟩
    rw [hbin] at hext
    refine (mem_sep dR).mpr ⟨mem_funcs.mpr hext.1, ?_⟩
    have hf : (fun o : Option (Fin m) =>
        (fun j : Fin (m + 1) => if j.1 < 1 then app (up (op ∅ z) (op ∅ z)) (natV j.1)
          else vAt (j.1 - 1)) (idx o)) = extendEnv v z := by
      funext o; cases o with
      | none => exact hext.2.2
      | some i =>
        dsimp only [idx, extendEnv, vAt]
        have hnot : ¬ (i.1 + 1 < 1) := by omega
        have hlt : i.1 + 1 - 1 < m := by omega
        simp only [hnot, ite_false, hlt, dite_true]
        have hfeq : (⟨i.1 + 1 - 1, hlt⟩ : Fin m) = i := Fin.ext (show i.1 + 1 - 1 = i.1 by omega)
        rw [hfeq]
    exact (Formula.sat_mapVar idx φ _).mpr (hf.symm ▸ hsat)
  · rintro ⟨hz, hmem⟩
    have hext := isFun_ext_succ hfun0 hz
    have hbin : bin (∅ : V) (up (op ∅ z) (op ∅ z)) = up (op ∅ z) (op ∅ z) := ext fun w => by
      rw [mem_bin]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty _ h0).elim) id, Or.inr⟩
    rw [hbin] at hext
    have hsat := ((mem_sep dR).mp hmem).2
    have hmv := (Formula.sat_mapVar idx φ _).mp hsat
    have hf : (fun o : Option (Fin m) =>
        (fun j : Fin (m + 1) => if j.1 < 1 then app (up (op ∅ z) (op ∅ z)) (natV j.1)
          else vAt (j.1 - 1)) (idx o)) = extendEnv v z := by
      funext o; cases o with
      | none => exact hext.2.2
      | some i =>
        dsimp only [idx, extendEnv, vAt]
        have hnot : ¬ (i.1 + 1 < 1) := by omega
        have hlt : i.1 + 1 - 1 < m := by omega
        simp only [hnot, ite_false, hlt, dite_true]
        have hfeq : (⟨i.1 + 1 - 1, hlt⟩ : Fin m) = i := Fin.ext (show i.1 + 1 - 1 = i.1 by omega)
        rw [hfeq]
    exact ⟨hz, hf ▸ hmv⟩

theorem sub_gDef_of_trans {X : V} (hX : TransSet X) : X ⊆ gDef X := by
  intro a ha
  have h1 := gDef_meta_formula_sep X (m := 1) (Formula.mem none (some ⟨0, by omega⟩))
    (fun _ => a) (fun _ => ha)
  have d1 : D₁ (fun z => (Formula.mem none (some (⟨0, by omega⟩ : Fin 1))).sat X
      (extendEnv (fun _ : Fin 1 => a) z)) := fun du =>
    Formula.sat_df (Formula.mem none (some (⟨0, by omega⟩ : Fin 1))) (DT.par X) (fun o => by
      cases o with | none => exact du | some _ => exact DT.par a)
  have heq : sep X (fun z => (Formula.mem none (some ⟨0, by omega⟩)).sat X
      (extendEnv (fun _ : Fin 1 => a) z)) = a := by
    apply ext; intro z
    rw [mem_sep d1]
    simp only [Formula.sat, extendEnv]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hX a ha z h, h⟩⟩
  exact heq ▸ h1

theorem sep_three_lits_mem_gDef {X a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    sep X (fun z => z ∉ a ∧ z ≠ a ∧ z ≠ b) ∈ gDef X := by
  let φ : Formula (Option (Fin 2)) :=
    ((Formula.mem none (some ⟨0, by omega⟩)).neg).and
      (((Formula.eq none (some ⟨0, by omega⟩)).neg).and
        ((Formula.eq none (some ⟨1, by omega⟩)).neg))
  let v : Fin 2 → V := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  have hv : ∀ i, v i ∈ X := fun i => match i with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb
  have h1 := gDef_meta_formula_sep X φ v hv
  have dφ : D₁ (fun z => φ.sat X (extendEnv v z)) := fun du =>
    Formula.sat_df φ (DT.par X) (fun o => by
      cases o with | none => exact du | some i => exact DT.par (v i))
  have heq : sep X (fun z => φ.sat X (extendEnv v z)) =
      sep X (fun z => z ∉ a ∧ z ≠ a ∧ z ≠ b) := by
    apply ext; intro z
    rw [mem_sep dφ, mem_sep (by definable)]
    rfl
  exact heq ▸ h1

/-! ## Section 2: General `CumOmegaStep`, `lOmega` (`L_ω(A)`), `vOmega` (`V_ω(A)`),
Birth-Level Theorem, and Unconditional Pure-`ZF` Refutations -/

/-- Any definable cumulative step operator `F` lying between quantifier-free `Def` and `pow`
(instantiated by BOTH textbook Gödel `gDef` and full `pow`). -/
structure CumOmegaStep (F : V → V) : Prop where
  df : T₁ F
  sub : ∀ X, TransSet X → X ⊆ F X
  sub_pow : ∀ X, TransSet X → F X ⊆ pow X
  sep3 : ∀ X a b, TransSet X → a ∈ X → b ∈ X →
    sep X (fun z => z ∉ a ∧ z ≠ a ∧ z ≠ b) ∈ F X

theorem cumOmegaStep_gDef : CumOmegaStep (gDef (V := V)) :=
  ⟨by definable, fun _ hX => sub_gDef_of_trans hX, fun X _ => gDef_sub_pow X,
   fun _ _ _ _ ha hb => sep_three_lits_mem_gDef ha hb⟩

theorem cumOmegaStep_pow : CumOmegaStep (pow (V := V)) :=
  ⟨by definable, fun _ hX z hz => mem_pow.mpr (hX z hz), fun _ _ _ h => h,
   fun _ _ _ _ _ _ => mem_pow.mpr (fun _ hz => ((mem_sep (by definable)).mp hz).1)⟩

/-- `ω`-cumulative closure `⋃_{n ∈ ω} F^n(A)`. -/
def cumOmega (F : V → V) (A : V) : V :=
  un (repl (omega V) (fun n => app (omegaRec A F) n))

/-- Exact `L_ω(A) = ⋃_{n ∈ ω} Def^n(A)`. -/
def lOmega (A : V) : V := cumOmega gDef A

/-- Exact `V_ω(A) = ⋃_{n ∈ ω} P^n(A)`. -/
def vOmega (A : V) : V := cumOmega pow A

/-- `F`-`ω`-Proto-Berkeley ordinal (using full first-order `Elementary`). -/
def CumOmegaProtoBerkeley (F : V → V) (δ : V) : Prop :=
  Ord δ ∧ ∀ A, TransSet A → δ ∈ A →
    ∃ q c, Elementary (cumOmega F A) q ∧ CriticalAt q c ∧ c ∈ δ

/-- **`L_ω(A)`-Proto-Berkeley** (using textbook Gödel `gDef` and full `Elementary`). -/
def LOmegaProtoBerkeley (δ : V) : Prop := CumOmegaProtoBerkeley gDef δ

/-- **`V_ω(A)`-Proto-Berkeley** (using full power set `pow` and full `Elementary`). -/
def VOmegaProtoBerkeley (δ : V) : Prop := CumOmegaProtoBerkeley pow δ

theorem cumOmega_stage_trans {F : V → V} (hF : CumOmegaStep F) {A : V} (hA : TransSet A) :
    ∀ n, n ∈ omega V → TransSet (app (omegaRec A F) n) := by
  have df : T₁ F := hF.df
  refine omega_induction (fun n => TransSet (app (omegaRec A F) n)) (by definable) ?_ ?_
  · rw [omegaRec_zero df]; exact hA
  · intro n hn ih x hx y hy
    rw [omegaRec_succ df hn] at hx ⊢
    exact hF.sub _ ih y (mem_pow.mp (hF.sub_pow _ ih x hx) y hy)

theorem cumOmega_trans {F : V → V} (hF : CumOmegaStep F) {A : V} (hA : TransSet A) :
    TransSet (cumOmega F A) := by
  have df : T₁ F := hF.df
  intro x hx y hy
  obtain ⟨w, hw, hxw⟩ := mem_un.mp hx
  obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hw
  exact mem_un.mpr ⟨_, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩,
    cumOmega_stage_trans hF hA n hn x hxw y hy⟩

theorem sub_cumOmega {F : V → V} (hF : CumOmegaStep F) (A : V) : A ⊆ cumOmega F A := by
  have df : T₁ F := hF.df
  intro x hx
  exact mem_un.mpr ⟨app (omegaRec A F) ∅,
    (mem_repl (by definable)).mpr ⟨∅, empty_mem_omega, rfl⟩,
    by rw [omegaRec_zero df]; exact hx⟩

theorem step1_sub_cumOmega {F : V → V} (hF : CumOmegaStep F) (A : V) : F A ⊆ cumOmega F A := by
  have df : T₁ F := hF.df
  intro x hx
  refine mem_un.mpr ⟨app (omegaRec A F) (succ ∅),
    (mem_repl (by definable)).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, rfl⟩, ?_⟩
  rw [omegaRec_succ df empty_mem_omega, omegaRec_zero df]
  exact hx

/-- Internal singleton iteration `n ↦ { ... {x} ... }` on `omega V`. -/
def singIter (x : V) : V := omegaRec x (fun y => up y y)

theorem singIter_zero (x : V) : app (singIter x) ∅ = x :=
  omegaRec_zero (by definable)

theorem singIter_succ {x n : V} (hn : n ∈ omega V) :
    app (singIter x) (succ n) = up (app (singIter x) n) (app (singIter x) n) :=
  omegaRec_succ (by definable) hn

/-- **THE BIRTH-LEVEL THEOREM (4-Line Core Lemma, Valid in EVERY Model of `ZF`):**
If `S ∈ cumOmega F A` contains `x` and is closed under singletons `y ↦ {y}`, then `x ∈ A`! -/
theorem birth_level_singleton {F : V → V} (hF : CumOmegaStep F) {A S x : V}
    (hA : TransSet A) (hS : S ∈ cumOmega F A) (hx : x ∈ S)
    (hclosed : ∀ y, y ∈ S → up y y ∈ S) : x ∈ A := by
  have df : T₁ F := hF.df
  obtain ⟨w, hw, hSw⟩ := mem_un.mp hS
  obtain ⟨N, hN, rfl⟩ := (mem_repl (by definable)).mp hw
  have hIter_in_S : ∀ k, k ∈ omega V → app (singIter x) k ∈ S := by
    refine omega_induction (fun k => app (singIter x) k ∈ S) (by unfold singIter; definable) ?_ ?_
    · rw [singIter_zero]; exact hx
    · intro k hk ih
      rw [singIter_succ hk]
      exact hclosed _ ih
  have hIterN : app (singIter x) N ∈ app (omegaRec A F) N :=
    cumOmega_stage_trans hF hA N hN S hSw _ (hIter_in_S N hN)
  let Q := sep (succ N) (fun r => app (singIter x) r ∈ app (omegaRec A F) r)
  have dQ : D₁ (fun r => app (singIter x) r ∈ app (omegaRec A F) r) := by
    unfold singIter; definable
  have hNQ : N ∈ Q := (mem_sep dQ).mpr ⟨self_mem_succ N, hIterN⟩
  have hQsub : Q ⊆ succ N := fun _ h => ((mem_sep dQ).mp h).1
  obtain ⟨r₀, hr₀Q, hr₀min⟩ := (ord_of_mem_omega hN).succ.minimal hQsub (neEmpty_of_mem hNQ)
  obtain ⟨hr₀_sn, hr₀_mem⟩ := (mem_sep dQ).mp hr₀Q
  have hr₀ω : r₀ ∈ omega V := ord_omega.mem_trans (succ_mem_omega hN) hr₀_sn
  rcases omega_zero_or_succ hr₀ω with rfl | ⟨r, hrω, rfl⟩
  · rw [singIter_zero, omegaRec_zero df] at hr₀_mem
    exact hr₀_mem
  · rw [singIter_succ hrω, omegaRec_succ df hrω] at hr₀_mem
    have htr := cumOmega_stage_trans hF hA r hrω
    have hsub : up (app (singIter x) r) (app (singIter x) r) ⊆ app (omegaRec A F) r :=
      mem_pow.mp (hF.sub_pow _ htr _ hr₀_mem)
    have hr_mem : app (singIter x) r ∈ app (omegaRec A F) r :=
      hsub _ (mem_up.mpr (.inl rfl))
    have hr_sn : r ∈ succ N :=
      (ord_of_mem_omega hN).succ.mem_trans hr₀_sn (self_mem_succ r)
    have hrQ : r ∈ Q := (mem_sep dQ).mpr ⟨hr_sn, hr_mem⟩
    have hle : succ r ⊆ r := hr₀min r hrQ
    exact (mem_not_self r (hle r (self_mem_succ r))).elim

/-! ### Singleton-Tower Pinning Hull `singPinHull δ p` -/

def singBase (δ p : V) : V := hull (op δ (up p p))
def singMid (δ p : V) : V := up (singBase δ p) p
def singRoot (δ p : V) : V := up (singBase δ p) (singMid δ p)
def singTail (δ p : V) : V := repl (omega V) (fun n => app (singIter (singRoot δ p)) n)
def singPinHull (δ p : V) : V :=
  bin (bin (singBase δ p) (up (singBase δ p) (singMid δ p))) (singTail δ p)

theorem singBase_trans (δ p : V) : TransSet (singBase δ p) := trans_hull _

theorem singBase_parts (δ p : V) : δ ∈ singBase δ p ∧ p ∈ singBase δ p := by
  have h0 : op δ (up p p) ∈ singBase δ p := mem_own_hull _
  have h1 : up δ (up p p) ∈ singBase δ p :=
    singBase_trans δ p _ h0 _ (mem_up.mpr (.inr rfl))
  have hδ : δ ∈ singBase δ p := singBase_trans δ p _ h1 _ (mem_up.mpr (.inl rfl))
  have hpp : up p p ∈ singBase δ p := singBase_trans δ p _ h1 _ (mem_up.mpr (.inr rfl))
  have hp : p ∈ singBase δ p := singBase_trans δ p _ hpp _ (mem_up.mpr (.inl rfl))
  exact ⟨hδ, hp⟩

theorem mem_singTail_iff {δ p z : V} :
    z ∈ singTail δ p ↔ ∃ n, n ∈ omega V ∧ z = app (singIter (singRoot δ p)) n := by
  unfold singTail
  have d : T₁ (fun n => app (singIter (singRoot δ p)) n) := by unfold singIter; definable
  rw [mem_repl d]

theorem mem_singPinHull_iff {δ p z : V} :
    z ∈ singPinHull δ p ↔
      z ∈ singBase δ p ∨ z = singBase δ p ∨ z = singMid δ p ∨ z ∈ singTail δ p := by
  unfold singPinHull
  rw [mem_bin, mem_bin, mem_up]
  constructor
  · rintro ((h1 | h2 | h3) | h4)
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr h4))
  · rintro (h1 | h2 | h3 | h4)
    · exact .inl (.inl h1)
    · exact .inl (.inr (.inl h2))
    · exact .inl (.inr (.inr h3))
    · exact .inr h4

theorem singPinHull_trans (δ p : V) : TransSet (singPinHull δ p) := by
  intro x hx y hy
  rcases mem_singPinHull_iff.mp hx with hB | hxB | hxM | hT
  · exact mem_singPinHull_iff.mpr (.inl (singBase_trans δ p x hB y hy))
  · rw [hxB] at hy; exact mem_singPinHull_iff.mpr (.inl hy)
  · rw [hxM] at hy
    rcases mem_up.mp hy with hy1 | hy2
    · rw [hy1]; exact mem_singPinHull_iff.mpr (.inr (.inl rfl))
    · rw [hy2]; exact mem_singPinHull_iff.mpr (.inl (singBase_parts δ p).2)
  · obtain ⟨n, hn, hxT⟩ := mem_singTail_iff.mp hT
    rw [hxT] at hy
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [singIter_zero] at hy
      rcases mem_up.mp hy with hy1 | hy2
      · rw [hy1]; exact mem_singPinHull_iff.mpr (.inr (.inl rfl))
      · rw [hy2]; exact mem_singPinHull_iff.mpr (.inr (.inr (.inl rfl)))
    · rw [singIter_succ hk, mem_up] at hy
      rcases hy with hy1 | hy2 <;>
        exact mem_singPinHull_iff.mpr (.inr (.inr (.inr (mem_singTail_iff.mpr ⟨k, hk, by assumption⟩))))

theorem singRoot_mem_hull_iter (δ p : V) :
    ∀ n, n ∈ omega V → singRoot δ p ∈ hull (app (singIter (singRoot δ p)) n) := by
  refine omega_induction (fun n => singRoot δ p ∈ hull (app (singIter (singRoot δ p)) n))
    (by unfold singIter; definable) ?_ ?_
  · rw [singIter_zero]; exact mem_own_hull _
  · intro n hn ih
    rw [singIter_succ hn]
    have hmem : app (singIter (singRoot δ p)) n ∈ hull (up (app (singIter (singRoot δ p)) n)
        (app (singIter (singRoot δ p)) n)) :=
      trans_hull _ _ (mem_own_hull _) _ (mem_up.mpr (.inl rfl))
    exact hull_minimal (trans_hull _) hmem _ ih

theorem singTail_disjoint (δ p : V) {z : V} (hz : z ∈ singTail δ p) :
    z ∉ singBase δ p ∧ z ≠ singBase δ p ∧ z ≠ singMid δ p := by
  obtain ⟨n, hn, rfl⟩ := mem_singTail_iff.mp hz
  have hroot : singRoot δ p ∈ hull (app (singIter (singRoot δ p)) n) :=
    singRoot_mem_hull_iter δ p n hn
  have hB_in_r : singBase δ p ∈ singRoot δ p := mem_up.mpr (.inl rfl)
  have hM_in_r : singMid δ p ∈ singRoot δ p := mem_up.mpr (.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have hrB : singRoot δ p ∈ singBase δ p := hull_minimal (singBase_trans δ p) h1 _ hroot
    exact mem_asymm hB_in_r hrB
  · intro h2
    rw [h2] at hroot
    have htr : TransSet (succ (singBase δ p)) := fun x hx y hy => by
      rcases mem_succ.mp hx with h1 | rfl
      · exact mem_succ.mpr (.inl (singBase_trans δ p x h1 y hy))
      · exact mem_succ.mpr (.inl hy)
    have hr := hull_minimal htr (self_mem_succ (singBase δ p)) _ hroot
    rcases mem_succ.mp hr with h1 | h1
    · exact mem_asymm hB_in_r h1
    · exact mem_not_self _ (h1 ▸ hB_in_r)
  · intro h3
    rw [h3] at hroot
    let W := bin (succ (singBase δ p)) (up (singMid δ p) (singMid δ p))
    have hW : TransSet W := fun x hx y hy => by
      rcases mem_bin.mp hx with h1 | h2
      · rcases mem_succ.mp h1 with h1' | rfl
        · exact mem_bin.mpr (.inl (mem_succ.mpr (.inl (singBase_trans δ p x h1' y hy))))
        · exact mem_bin.mpr (.inl (mem_succ.mpr (.inl hy)))
      · rcases mem_up.mp h2 with hxM | hxM <;>
        · rw [hxM] at hy
          rcases mem_up.mp hy with hy1 | hy2
          · rw [hy1]; exact mem_bin.mpr (.inl (self_mem_succ (singBase δ p)))
          · rw [hy2]; exact mem_bin.mpr (.inl (mem_succ.mpr (.inl (singBase_parts δ p).2)))
    have hr := hull_minimal hW (mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))) _ hroot
    rcases mem_bin.mp hr with h1 | h2
    · rcases mem_succ.mp h1 with h1' | h1'
      · exact mem_asymm hB_in_r h1'
      · exact mem_not_self _ (h1' ▸ hB_in_r)
    · rcases mem_up.mp h2 with h2' | h2' <;>
        exact mem_not_self _ (h2' ▸ hM_in_r)

theorem singTail_eq_sep3 (δ p : V) :
    singTail δ p = sep (singPinHull δ p)
      (fun z => z ∉ singBase δ p ∧ z ≠ singBase δ p ∧ z ≠ singMid δ p) := by
  apply ext; intro z
  rw [mem_sep (by definable), mem_singPinHull_iff]
  constructor
  · intro hz
    exact ⟨.inr (.inr (.inr hz)), singTail_disjoint δ p hz⟩
  · rintro ⟨h1 | h2 | h3 | hz, hna, hnb, hnc⟩
    · exact (hna h1).elim
    · exact (hnb h2).elim
    · exact (hnc h3).elim
    · exact hz

theorem sing_not_mem_hull_base_mid (δ p : V) :
    up (singBase δ p) (singBase δ p) ∉ singPinHull δ p ∧
    up (singMid δ p) (singMid δ p) ∉ singPinHull δ p := by
  have hB_in_M : singBase δ p ∈ singMid δ p := mem_up.mpr (.inl rfl)
  have hBM_ne : singBase δ p ≠ singMid δ p := fun h => mem_not_self _ (h ▸ hB_in_M)
  have hBp_ne : singBase δ p ≠ p := fun h => mem_not_self _ (h ▸ (singBase_parts δ p).2)
  constructor
  · intro h
    rcases mem_singPinHull_iff.mp h with h1 | h2 | h3 | h4
    · exact mem_not_self _ (singBase_trans δ p _ h1 _ (mem_up.mpr (.inl rfl)))
    · exact mem_not_self _ (h2 ▸ mem_up.mpr (.inl rfl))
    · have hp : p ∈ up (singBase δ p) (singBase δ p) := h3.symm ▸ mem_up.mpr (.inr rfl)
      rcases mem_up.mp hp with h' | h' <;> exact hBp_ne h'.symm
    · obtain ⟨n, hn, heq⟩ := mem_singTail_iff.mp h4
      rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
      · rw [singIter_zero] at heq
        have hm : singMid δ p ∈ up (singBase δ p) (singBase δ p) := heq.symm ▸ mem_up.mpr (.inr rfl)
        rcases mem_up.mp hm with h' | h' <;> exact hBM_ne h'.symm
      · rw [singIter_succ hk] at heq
        have hBk := up_singleton_inj heq
        exact (singTail_disjoint δ p (mem_singTail_iff.mpr ⟨k, hk, rfl⟩)).2.1 hBk.symm
  · intro h
    rcases mem_singPinHull_iff.mp h with h1 | h2 | h3 | h4
    · have hM := singBase_trans δ p _ h1 _ (mem_up.mpr (.inl rfl))
      exact mem_asymm hB_in_M hM
    · exact mem_asymm hB_in_M (h2 ▸ mem_up.mpr (.inl rfl))
    · exact mem_not_self _ (h3 ▸ mem_up.mpr (.inl rfl))
    · obtain ⟨n, hn, heq⟩ := mem_singTail_iff.mp h4
      rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
      · rw [singIter_zero] at heq
        have hb : singBase δ p ∈ up (singMid δ p) (singMid δ p) := heq.symm ▸ mem_up.mpr (.inl rfl)
        rcases mem_up.mp hb with h' | h' <;> exact hBM_ne h'
      · rw [singIter_succ hk] at heq
        have hMk := up_singleton_inj heq
        exact (singTail_disjoint δ p (mem_singTail_iff.mpr ⟨k, hk, rfl⟩)).2.2 hMk.symm

/-! ### Parameter-Free First-Order Formulas Pinning `singRoot δ p` inside `cumOmega F (singPinHull δ p)` -/

/-- Formula saying `x = {y}` (`∀ w, w ∈ x ↔ w = y`). -/
def singEqF {α : Type} (x y : α) : Formula α :=
  Formula.all ((Formula.mem none (some x)).equiv (Formula.eq none (some y)))

theorem singEqF_spec {M : V} {α : Type} (hM : TransSet M) {x y : α} {v : α → V}
    (hx : v x ∈ M) (hy : v y ∈ M) :
    (singEqF x y).sat M v ↔ v x = up (v y) (v y) := by
  simp only [singEqF, Formula.sat, Formula.sat_equiv, extendEnv]
  constructor
  · intro h
    apply ext; intro w
    rw [mem_up]
    by_cases hwM : w ∈ M
    · exact (h w hwM).trans ⟨Or.inl, fun ho => ho.elim id id⟩
    · constructor
      · intro hwx; exact (hwM (hM _ hx w hwx)).elim
      · rintro (rfl | rfl) <;> exact (hwM hy).elim
  · intro heq w _
    rw [heq, mem_up, or_self]

/-- Parameter-free formula `Φ(x)`: `∃ S, x ∈ S ∧ ∀ y ∈ S, ∃ z ∈ S, z = {y}`. -/
def phiSingF {α : Type} (x : α) : Formula α :=
  exSat ((Formula.mem (some x) none).and
    (Formula.all ((Formula.mem none (some none)).imp
      (exSat ((Formula.mem none (some (some none))).and (singEqF none (some none)))))))

theorem phiSingF_spec {M : V} {α : Type} (hM : TransSet M) {x : α} {v : α → V} :
    (phiSingF x).sat M v ↔ ∃ S, S ∈ M ∧ v x ∈ S ∧ ∀ y, y ∈ S → up y y ∈ S := by
  simp only [phiSingF, Formula.sat_ex, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨S, hSM, hxS, hcl⟩
    refine ⟨S, hSM, hxS, fun y hyS => ?_⟩
    have hyM : y ∈ M := hM S hSM y hyS
    obtain ⟨z, hzM, hzS, hzeq⟩ := hcl y hyM hyS
    have heq := (singEqF_spec hM (x := none) (y := some none)
      (v := extendEnv (extendEnv (extendEnv v S) y) z) hzM hyM).mp hzeq
    exact heq ▸ hzS
  · rintro ⟨S, hSM, hxS, hcl⟩
    refine ⟨S, hSM, hxS, fun y hyM hyS => ?_⟩
    have hupS : up y y ∈ S := hcl y hyS
    have hupM : up y y ∈ M := hM S hSM _ hupS
    refine ⟨up y y, hupM, hupS, ?_⟩
    exact (singEqF_spec hM (x := none) (y := some none)
      (v := extendEnv (extendEnv (extendEnv v S) y) (up y y)) hupM hyM).mpr rfl

/-- Parameter-free formula `Root(x)`: `Φ(x) ∧ ¬ ∃ y, Φ(y) ∧ x = {y}`. -/
def rootSingF {α : Type} (x : α) : Formula α :=
  (phiSingF x).and (exSat ((phiSingF none).and (singEqF (some x) none))).neg

theorem rootSingF_spec {M : V} {α : Type} (hM : TransSet M) {x : α} {v : α → V}
    (hx : v x ∈ M) :
    (rootSingF x).sat M v ↔
      (∃ S, S ∈ M ∧ v x ∈ S ∧ ∀ y, y ∈ S → up y y ∈ S) ∧
      ¬ ∃ y, y ∈ M ∧ (∃ S, S ∈ M ∧ y ∈ S ∧ ∀ w, w ∈ S → up w w ∈ S) ∧ v x = up y y := by
  simp only [rootSingF, Formula.sat, Formula.sat_ex]
  rw [phiSingF_spec hM]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨y, hyM, hphi, hsing⟩
    exact ⟨y, hyM, (phiSingF_spec hM).mp hphi,
      (singEqF_spec hM (x := some x) (y := none) (v := extendEnv v y) hx hyM).mp hsing⟩
  · rintro ⟨y, hyM, hphi, heq⟩
    exact ⟨y, hyM, (phiSingF_spec hM).mpr hphi,
      (singEqF_spec hM (x := some x) (y := none) (v := extendEnv v y) hx hyM).mpr heq⟩

/-- Parameter-free formula `Θ_0(x)` uniquely defining `singRoot δ p` inside `cumOmega F (singPinHull δ p)`:
`Root(x) ∧ ∃ a ∈ x, Trans(a) ∧ ∀ z, Root(z) → z ∈ a ∨ z = x`. -/
def thetaPinF : Formula Unit :=
  (rootSingF ()).and
    (exSat ((Formula.mem none (some ())).and
      ((transSatF none).and
        (Formula.all ((rootSingF none).imp
          ((Formula.mem none (some none)).or (Formula.eq none (some (some ())))))))))

/-- Every `Elementary (cumOmega F (singPinHull δ p)) q` MUST fix `singRoot δ p`, `singBase δ p`,
`singMid δ p`, and `p`! -/
theorem Elementary.cumOmega_singPinHull_fixes {F : V → V} (hF : CumOmegaStep F) {δ p q : V}
    (eq : Elementary (cumOmega F (singPinHull δ p)) q) :
    app q (singRoot δ p) = singRoot δ p ∧ app q p = p := by
  let A := singPinHull δ p
  let M := cumOmega F A
  have hA : TransSet A := singPinHull_trans δ p
  have hM : TransSet M := cumOmega_trans hF hA
  have hBM_A : singBase δ p ∈ A := mem_singPinHull_iff.mpr (.inr (.inl rfl))
  have hMid_A : singMid δ p ∈ A := mem_singPinHull_iff.mpr (.inr (.inr (.inl rfl)))
  have hRoot_A : singRoot δ p ∈ A :=
    mem_singPinHull_iff.mpr (.inr (.inr (.inr (mem_singTail_iff.mpr ⟨∅, empty_mem_omega, (singIter_zero _).symm⟩))))
  have hRoot_M : singRoot δ p ∈ M := sub_cumOmega hF A _ hRoot_A
  have hB_M : singBase δ p ∈ M := sub_cumOmega hF A _ hBM_A
  have hMid_M : singMid δ p ∈ M := sub_cumOmega hF A _ hMid_A
  have hTail_M : singTail δ p ∈ M := by
    apply step1_sub_cumOmega hF A
    rw [singTail_eq_sep3]
    exact hF.sep3 A (singBase δ p) (singMid δ p) hA hBM_A hMid_A
  have hTail_cl : ∀ y, y ∈ singTail δ p → up y y ∈ singTail δ p := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_singTail_iff.mp hy
    exact mem_singTail_iff.mpr ⟨succ n, succ_mem_omega hn, (singIter_succ hn).symm⟩
  have hPhi_u : ∀ n, n ∈ omega V →
      ∃ S, S ∈ M ∧ app (singIter (singRoot δ p)) n ∈ S ∧ ∀ y, y ∈ S → up y y ∈ S :=
    fun n hn => ⟨singTail δ p, hTail_M, mem_singTail_iff.mpr ⟨n, hn, rfl⟩, hTail_cl⟩
  have hPhi_mem : ∀ x, x ∈ M →
      (∃ S, S ∈ M ∧ x ∈ S ∧ ∀ y, y ∈ S → up y y ∈ S) →
      x ∈ singBase δ p ∨ x ∈ singTail δ p := by
    intro x _ ⟨S, hSM, hxS, hcl⟩
    have hxA : x ∈ A := birth_level_singleton hF hA hSM hxS hcl
    have hupA : up x x ∈ A := birth_level_singleton hF hA hSM (hcl x hxS) hcl
    rcases mem_singPinHull_iff.mp hxA with hB | hxB | hxM | hT
    · exact .inl hB
    · rw [hxB] at hupA; exact ((sing_not_mem_hull_base_mid δ p).1 hupA).elim
    · rw [hxM] at hupA; exact ((sing_not_mem_hull_base_mid δ p).2 hupA).elim
    · exact .inr hT
  have hRoot_u0 : (rootSingF ()).sat M (fun _ => singRoot δ p) := by
    rw [rootSingF_spec hM (x := ()) (v := fun _ => singRoot δ p) hRoot_M]
    refine ⟨hPhi_u ∅ empty_mem_omega |> fun h => by rw [singIter_zero] at h; exact h, ?_⟩
    rintro ⟨y, _, _, heq⟩
    have h1 : singBase δ p ∈ up y y := heq ▸ mem_up.mpr (.inl rfl)
    have h2 : singMid δ p ∈ up y y := heq ▸ mem_up.mpr (.inr rfl)
    have hy1 : singBase δ p = y := by rcases mem_up.mp h1 with h | h <;> exact h
    have hy2 : singMid δ p = y := by rcases mem_up.mp h2 with h | h <;> exact h
    have hB_in_M : singBase δ p ∈ singMid δ p := mem_up.mpr (.inl rfl)
    exact mem_not_self _ ((hy1.trans hy2.symm) ▸ hB_in_M)
  have hRoot_class : ∀ z, z ∈ M → (rootSingF ()).sat M (fun _ => z) →
      z ∈ singBase δ p ∨ z = singRoot δ p := by
    intro z hzM hrz
    rw [rootSingF_spec hM (x := ()) (v := fun _ => z) hzM] at hrz
    rcases hPhi_mem z hzM hrz.1 with hB | hT
    · exact .inl hB
    · obtain ⟨n, hn, rfl⟩ := mem_singTail_iff.mp hT
      rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
      · rw [singIter_zero]; exact .inr rfl
      · exfalso
        apply hrz.2
        have hukM : app (singIter (singRoot δ p)) k ∈ M :=
          sub_cumOmega hF A _ (mem_singPinHull_iff.mpr (.inr (.inr (.inr (mem_singTail_iff.mpr ⟨k, hk, rfl⟩)))))
        exact ⟨app (singIter (singRoot δ p)) k, hukM, hPhi_u k hk, singIter_succ hk⟩
  have hsat_u0 : thetaPinF.sat M (fun _ => singRoot δ p) := by
    simp only [thetaPinF, Formula.sat, Formula.sat_ex, Formula.sat_imp, Formula.sat_or, extendEnv]
    refine ⟨hRoot_u0, singBase δ p, hB_M, mem_up.mpr (.inl rfl),
      (transSatF_spec hM hB_M).mpr (singBase_trans δ p), ?_⟩
    intro z hzM hrz
    have hrz' : (rootSingF ()).sat M (fun _ : Unit => z) := by
      have h1 := (rootSingF_spec hM (x := none)
        (v := extendEnv (extendEnv (fun _ : Unit => singRoot δ p) (singBase δ p)) z) hzM).mp hrz
      exact (rootSingF_spec hM (x := ()) (v := fun _ : Unit => z) hzM).mpr h1
    exact hRoot_class z hzM hrz'
  have hq_sat := (eq.2 thetaPinF (fun _ : Unit => singRoot δ p) (fun _ => hRoot_M)).mp hsat_u0
  have hqu0M : app q (singRoot δ p) ∈ M := eq.1.app hRoot_M
  have hq_u0 : app q (singRoot δ p) = singRoot δ p := by
    apply Classical.byContradiction
    intro hne
    simp only [thetaPinF, Formula.sat, Formula.sat_ex, Formula.sat_imp, Formula.sat_or, extendEnv] at hq_sat
    obtain ⟨hrq, a, haM, ha_in, _, hall⟩ := hq_sat
    have hq_in_B : app q (singRoot δ p) ∈ singBase δ p :=
      (hRoot_class _ hqu0M hrq).resolve_right hne
    have hru0' : (rootSingF none).sat M
        (extendEnv (extendEnv (fun _ : Unit => app q (singRoot δ p)) a) (singRoot δ p)) := by
      have h1 := (rootSingF_spec hM (x := ()) (v := fun _ : Unit => singRoot δ p) hRoot_M).mp hRoot_u0
      exact (rootSingF_spec hM (x := none)
        (v := extendEnv (extendEnv (fun _ : Unit => app q (singRoot δ p)) a) (singRoot δ p)) hRoot_M).mpr h1
    rcases hall (singRoot δ p) hRoot_M hru0' with hu0_a | heq_bad
    · have ha_B : a ∈ singBase δ p := singBase_trans δ p _ hq_in_B a ha_in
      have hu0_B : singRoot δ p ∈ singBase δ p := singBase_trans δ p a ha_B _ hu0_a
      exact mem_asymm (mem_up.mpr (.inl rfl)) hu0_B
    · exact hne heq_bad.symm
  have frag : Fragment M q := eq.fragment hM
  have hun1 : up (app q (singBase δ p)) (app q (singMid δ p)) = up (singBase δ p) (singMid δ p) := by
    have h1 := frag.unordered hRoot_M
    change app q (singRoot δ p) = up (app q (singBase δ p)) (app q (singMid δ p)) at h1
    rw [hq_u0] at h1
    exact h1.symm
  have hqB : app q (singBase δ p) = singBase δ p := by
    rcases up_eq_iff_parts hun1 with ⟨hB, _⟩ | ⟨hBM, hMB⟩
    · exact hB
    · have hmem := (frag.preserves hB_M hMid_M).mp (mem_up.mpr (.inl rfl))
      rw [hBM, hMB] at hmem
      exact (mem_asymm (mem_up.mpr (.inl rfl)) hmem).elim
  have hqMid : app q (singMid δ p) = singMid δ p := by
    rcases up_eq_iff_parts hun1 with ⟨_, hMid⟩ | ⟨hBM, _⟩
    · exact hMid
    · have hB_in_M : singBase δ p ∈ singMid δ p := mem_up.mpr (.inl rfl)
      exact (mem_not_self _ ((hqB.symm.trans hBM) ▸ hB_in_M)).elim
  have hun2 : up (app q (singBase δ p)) (app q p) = up (singBase δ p) p := by
    have h1 := frag.unordered hMid_M
    change app q (singMid δ p) = up (app q (singBase δ p)) (app q p) at h1
    rw [hqMid] at h1
    exact h1.symm
  rw [hqB] at hun2
  have hqp : app q p = p := by
    rcases up_eq_iff_parts hun2 with ⟨_, hp⟩ | ⟨hBp, _⟩
    · exact hp
    · exact (mem_not_self _ (hBp ▸ (singBase_parts δ p).2)).elim
  exact ⟨hq_u0, hqp⟩

/-- **HEADLINE THEOREM 1A (Pure-`ZF` Unconditional Refutation of `CumOmegaProtoBerkeley`):**
For ANY step operator `F` with `Def_qf ⊆ F ⊆ P` (including BOTH textbook Gödel `gDef` and full `pow`),
NO ordinal `δ` can be `F`-`ω`-Proto-Berkeley! (Zero extra assumptions — not even `CofGtOmega`!) -/
theorem no_cumOmega_proto_berkeley {F : V → V} (hF : CumOmegaStep F) :
    ¬ ∃ δ : V, CumOmegaProtoBerkeley F δ := by
  rintro ⟨δ, oδ, hδ⟩
  have obtain_ctrl : ∀ {P : V → Prop}, Control P → ∃ q c, CriticalAt q c ∧ c ∈ δ ∧ P q := by
    intro P ⟨p, hp⟩
    let A := singPinHull δ p
    have hA := singPinHull_trans δ p
    have hM := cumOmega_trans hF hA
    have hδA : δ ∈ A := mem_singPinHull_iff.mpr (.inl (singBase_parts δ p).1)
    have hpM : p ∈ cumOmega F A := sub_cumOmega hF A _ (mem_singPinHull_iff.mpr (.inl (singBase_parts δ p).2))
    obtain ⟨q, c, eq, cp, hc⟩ := hδ A hA hδA
    have hfix := (eq.cumOmega_singPinHull_fixes hF).2
    exact ⟨q, c, cp, hc, hp hM (eq.fragment hM) hpM hfix⟩
  apply no_twoCall_proto (V := V)
  refine ⟨δ, ⟨oδ, ?_⟩, ?_⟩
  · obtain ⟨q, c, cp, hc, hreq⟩ := obtain_ctrl (control_call1 δ)
    exact ⟨q, c, cp, hc, hreq⟩
  · intro h s _ _ _ _ _
    have ctrl := ((control_lower (succ h) (localRecord (succ h))).and
      (control_fixed h)).and (control_fixed s)
    obtain ⟨q, c, cp, hc, ⟨m, eqh⟩, eqs⟩ := obtain_ctrl ctrl
    exact ⟨q, c, cp, hc, m, eqh, eqs⟩

/-- **HEADLINE THEOREM 1B (Pure-`ZF` Refutation of `L_ω(A)`-Proto-Berkeley):**
NO ordinal `δ` satisfies `∀ transitive A ∋ δ, ∃ q : L_ω(A) ≺ L_ω(A), crit(q) < δ`! -/
theorem no_lOmega_proto_berkeley : ¬ ∃ δ : V, LOmegaProtoBerkeley δ :=
  no_cumOmega_proto_berkeley cumOmegaStep_gDef

/-- **HEADLINE THEOREM 1C (Pure-`ZF` Refutation of `V_ω(A)`-Proto-Berkeley):**
NO ordinal `δ` satisfies `∀ transitive A ∋ δ, ∃ q : V_ω(A) ≺ V_ω(A), crit(q) < δ`! -/
theorem no_vOmega_proto_berkeley : ¬ ∃ δ : V, VOmegaProtoBerkeley δ :=
  no_cumOmega_proto_berkeley cumOmegaStep_pow

/-! ## Section 3: Transfinite Extension — Pure-`ZF` Refutation of `V_α(A)`-Proto-Berkeley
for EVERY Limit Ordinal `α > 0` -/

/-- Nonzero limit ordinal. -/
def LimOrd (α : V) : Prop :=
  Ord α ∧ (∅ : V) ∈ α ∧ ∀ β, β ∈ α → succ β ∈ α

/-- Cumulative power-set step starting from `A`: `V_0(A) = A`, `V_α(A) = ⋃_{β < α} P(V_β(A))`. -/
def vLevelStep (A α G : V) : V :=
  ifSet (α = ∅) A (un (repl α (fun β => pow (app G β))))

theorem vLevelStep_df (A : V) : T₂ (vLevelStep A) := by
  unfold vLevelStep; definable

theorem vLevelStep_local (A : V) {θ : V} (oθ : Ord θ) :
    PredLocal θ (fun u v => u ∈ v) (vLevelStep A) := by
  intro α hα u v heq
  unfold vLevelStep
  by_cases h0 : α = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    have hrepl : repl α (fun β => pow (app u β)) = repl α (fun β => pow (app v β)) := by
      apply ext; intro z
      rw [mem_repl (show T₁ (fun β => pow (app u β)) by definable),
          mem_repl (show T₁ (fun β => pow (app v β)) by definable)]
      have he : ∀ β, β ∈ α → app u β = app v β :=
        fun β hβ => app_eq_on (heq β (oθ.mem_trans hα hβ) hβ)
      exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ))⟩,
             fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ)).symm⟩⟩
    rw [hrepl]

def vLevelTable (A θ : V) : V := recGraph θ (fun u v => u ∈ v) (vLevelStep A)
def vLevel (α A : V) : V := app (vLevelTable A (succ α)) α

theorem vLevelTable_eq {A θ α : V} (oθ : Ord θ) (hα : α ∈ θ) :
    app (vLevelTable A θ) α = vLevelStep A α (vLevelTable A θ) :=
  (mem_wfOn θ).rec_eq (by definable) (vLevelStep_df A) (vLevelStep_local A oθ) hα

theorem vLevelTable_agree {A θ₁ θ₂ α : V} (o1 : Ord θ₁) (o2 : Ord θ₂)
    (h1 : α ∈ θ₁) (h2 : α ∈ θ₂) :
    app (vLevelTable A θ₁) α = app (vLevelTable A θ₂) α := by
  refine o1.induction
    (fun u => u ∈ θ₂ → app (vLevelTable A θ₁) u = app (vLevelTable A θ₂) u)
    (by unfold vLevelTable vLevelStep; definable) ?_ α h1 h2
  intro u hu1 ih hu2
  rw [vLevelTable_eq o1 hu1, vLevelTable_eq o2 hu2]
  unfold vLevelStep
  by_cases h0 : u = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    have hrepl : repl u (fun β => pow (app (vLevelTable A θ₁) β)) =
        repl u (fun β => pow (app (vLevelTable A θ₂) β)) := by
      apply ext; intro z
      rw [mem_repl (show T₁ (fun β => pow (app (vLevelTable A θ₁) β)) by definable),
          mem_repl (show T₁ (fun β => pow (app (vLevelTable A θ₂) β)) by definable)]
      exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (ih β hβ (o2.mem_trans hu2 hβ)))⟩,
             fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (ih β hβ (o2.mem_trans hu2 hβ))).symm⟩⟩
    rw [hrepl]

theorem vLevel_zero (A : V) : vLevel ∅ A = A := by
  rw [vLevel, vLevelTable_eq ord_empty.succ (self_mem_succ ∅), vLevelStep, ifSet_pos rfl]

theorem vLevel_pos_eq {α A : V} (oα : Ord α) (hne : α ≠ ∅) :
    vLevel α A = un (repl α (fun β => pow (vLevel β A))) := by
  rw [vLevel, vLevelTable_eq oα.succ (self_mem_succ α), vLevelStep, ifSet_neg hne]
  have d1 : T₁ (fun β : V => pow (app (vLevelTable A (succ α)) β)) := by definable
  have d2 : T₁ (fun β : V => pow (vLevel β A)) := by unfold vLevel vLevelTable vLevelStep; definable
  have hrepl : repl α (fun β => pow (app (vLevelTable A (succ α)) β)) =
      repl α (fun β => pow (vLevel β A)) := by
    apply ext; intro z
    rw [mem_repl d1, mem_repl d2]
    have he : ∀ β, β ∈ α → app (vLevelTable A (succ α)) β = vLevel β A := fun β hβ =>
      vLevelTable_agree oα.succ (oα.mem hβ).succ (mem_succ.mpr (.inl hβ)) (self_mem_succ β)
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ))⟩,
           fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ)).symm⟩⟩
  rw [hrepl]

theorem mem_vLevel_pos_iff {α A x : V} (oα : Ord α) (hne : α ≠ ∅) :
    x ∈ vLevel α A ↔ ∃ β, β ∈ α ∧ x ⊆ vLevel β A := by
  rw [vLevel_pos_eq oα hne, mem_un]
  have d : T₁ (fun β : V => pow (vLevel β A)) := by unfold vLevel vLevelTable vLevelStep; definable
  constructor
  · rintro ⟨w, hw, hxw⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_repl d).mp hw
    exact ⟨β, hβ, mem_pow.mp hxw⟩
  · rintro ⟨β, hβ, hsub⟩
    exact ⟨pow (vLevel β A), (mem_repl d).mpr ⟨β, hβ, rfl⟩, mem_pow.mpr hsub⟩

theorem vLevel_trans_and_mono {A : V} (hA : TransSet A) {α : V} (oα : Ord α) :
    TransSet (vLevel α A) ∧ ∀ β, β ∈ α → vLevel β A ⊆ vLevel α A := by
  refine oα.succ.induction
    (fun γ => TransSet (vLevel γ A) ∧ ∀ β, β ∈ γ → vLevel β A ⊆ vLevel γ A)
    (by unfold vLevel vLevelTable vLevelStep; definable) ?_ α (self_mem_succ α)
  intro γ hγ ih
  have oγ := oα.succ.mem hγ
  by_cases h0 : γ = ∅
  · subst h0
    rw [vLevel_zero]
    exact ⟨hA, fun _ h => (not_mem_empty _ h).elim⟩
  · have hmono : ∀ β, β ∈ γ → vLevel β A ⊆ vLevel γ A := fun β hβ x hx =>
      (mem_vLevel_pos_iff oγ h0).mpr ⟨β, hβ, (ih β hβ).1 x hx⟩
    refine ⟨?_, hmono⟩
    intro x hx y hy
    obtain ⟨β, hβ, hsub⟩ := (mem_vLevel_pos_iff oγ h0).mp hx
    exact hmono β hβ y (hsub y hy)

theorem vLevel_trans {A α : V} (hA : TransSet A) (oα : Ord α) : TransSet (vLevel α A) :=
  (vLevel_trans_and_mono hA oα).1

theorem vLevel_mono_mem {A α β : V} (hA : TransSet A) (oα : Ord α) (hβα : β ∈ α) :
    vLevel β A ⊆ vLevel α A :=
  (vLevel_trans_and_mono hA oα).2 β hβα

theorem vLevel_mono_sub {A α β : V} (hA : TransSet A) (oα : Ord α) (oβ : Ord β) (hsub : α ⊆ β) :
    vLevel α A ⊆ vLevel β A := by
  rcases (oα.subset_iff oβ).mp hsub with h | rfl
  · exact vLevel_mono_mem hA oβ h
  · exact fun _ h => h

theorem vLevel_succ {A α : V} (hA : TransSet A) (oα : Ord α) :
    vLevel (succ α) A = pow (vLevel α A) := by
  apply ext; intro x
  rw [mem_vLevel_pos_iff oα.succ (neEmpty_of_mem (self_mem_succ α)), mem_pow]
  constructor
  · rintro ⟨β, hβ, hsub⟩
    rcases mem_succ.mp hβ with hβα | rfl
    · exact fun z hz => vLevel_mono_mem hA oα hβα z (hsub z hz)
    · exact hsub
  · intro hsub
    exact ⟨α, self_mem_succ α, hsub⟩

theorem mem_vLevel_limit_iff {A α x : V} (hA : TransSet A) (hα : LimOrd α) :
    x ∈ vLevel α A ↔ ∃ β, β ∈ α ∧ x ∈ vLevel β A := by
  have hne : α ≠ ∅ := neEmpty_of_mem hα.2.1
  rw [mem_vLevel_pos_iff hα.1 hne]
  constructor
  · rintro ⟨β, hβ, hsub⟩
    exact ⟨succ β, hα.2.2 β hβ, by rw [vLevel_succ hA (hα.1.mem hβ)]; exact mem_pow.mpr hsub⟩
  · rintro ⟨β, hβ, hx⟩
    exact ⟨β, hβ, vLevel_trans hA (hα.1.mem hβ) x hx⟩

theorem ord_sub_vLevel {A α : V} (_hA : TransSet A) (oα : Ord α) : α ⊆ vLevel α A := by
  refine oα.succ.induction (fun γ => γ ⊆ vLevel γ A)
    (by unfold vLevel vLevelTable vLevelStep; definable) ?_ α (self_mem_succ α)
  intro γ hγ ih β hβγ
  have oγ := oα.succ.mem hγ
  exact (mem_vLevel_pos_iff oγ (neEmpty_of_mem hβγ)).mpr ⟨β, hβγ, ih β hβγ⟩

/-- Every ordinal in `vLevel α A` already belongs to `vLevel α B` whenever `Ord ∩ A ⊆ B`! -/
theorem ord_mem_vLevel_of_ord_cap {A B α : V} (_hB : TransSet B) (oα : Ord α)
    (hcap : ∀ η, Ord η → η ∈ A → η ∈ B) :
    ∀ η, Ord η → η ∈ vLevel α A → η ∈ vLevel α B := by
  refine oα.succ.induction (fun γ => ∀ η, Ord η → η ∈ vLevel γ A → η ∈ vLevel γ B)
    (by unfold vLevel vLevelTable vLevelStep; definable) ?_ α (self_mem_succ α)
  intro γ hγ ih η oη hη
  have oγ := oα.succ.mem hγ
  by_cases h0 : γ = ∅
  · subst h0
    rw [vLevel_zero] at hη ⊢
    exact hcap η oη hη
  · obtain ⟨β, hβγ, hsub⟩ := (mem_vLevel_pos_iff oγ h0).mp hη
    refine (mem_vLevel_pos_iff oγ h0).mpr ⟨β, hβγ, fun ζ hζη => ?_⟩
    exact ih β hβγ ζ (oη.mem hζη) (hsub ζ hζη)

/-- Cumulative successor-union tower `vTower x ξ`:
`vTower x ∅ = x`, `vTower x (succ ξ) = succ (vTower x ξ)`, `vTower x λ = ⋃_{ξ < λ} vTower x ξ`. -/
def vTowerStep (x α G : V) : V :=
  ifSet (α = ∅) x (un (repl α (fun β => succ (app G β))))

theorem vTowerStep_df (x : V) : T₂ (vTowerStep x) := by
  unfold vTowerStep; definable

theorem vTowerStep_local (x : V) {θ : V} (oθ : Ord θ) :
    PredLocal θ (fun u v => u ∈ v) (vTowerStep x) := by
  intro α hα u v heq
  unfold vTowerStep
  by_cases h0 : α = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    have hrepl : repl α (fun β => succ (app u β)) = repl α (fun β => succ (app v β)) := by
      apply ext; intro z
      rw [mem_repl (show T₁ (fun β => succ (app u β)) by definable),
          mem_repl (show T₁ (fun β => succ (app v β)) by definable)]
      have he : ∀ β, β ∈ α → app u β = app v β :=
        fun β hβ => app_eq_on (heq β (oθ.mem_trans hα hβ) hβ)
      exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (he β hβ))⟩,
             fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (he β hβ)).symm⟩⟩
    rw [hrepl]

def vTowerTable (x θ : V) : V := recGraph θ (fun u v => u ∈ v) (vTowerStep x)
def vTower (x ξ : V) : V := app (vTowerTable x (succ ξ)) ξ

theorem vTowerTable_eq {x θ α : V} (oθ : Ord θ) (hα : α ∈ θ) :
    app (vTowerTable x θ) α = vTowerStep x α (vTowerTable x θ) :=
  (mem_wfOn θ).rec_eq (by definable) (vTowerStep_df x) (vTowerStep_local x oθ) hα

theorem vTowerTable_agree {x θ₁ θ₂ α : V} (o1 : Ord θ₁) (o2 : Ord θ₂)
    (h1 : α ∈ θ₁) (h2 : α ∈ θ₂) :
    app (vTowerTable x θ₁) α = app (vTowerTable x θ₂) α := by
  refine o1.induction
    (fun u => u ∈ θ₂ → app (vTowerTable x θ₁) u = app (vTowerTable x θ₂) u)
    (by unfold vTowerTable vTowerStep; definable) ?_ α h1 h2
  intro u hu1 ih hu2
  rw [vTowerTable_eq o1 hu1, vTowerTable_eq o2 hu2]
  unfold vTowerStep
  by_cases h0 : u = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    have hrepl : repl u (fun β => succ (app (vTowerTable x θ₁) β)) =
        repl u (fun β => succ (app (vTowerTable x θ₂) β)) := by
      apply ext; intro z
      rw [mem_repl (show T₁ (fun β => succ (app (vTowerTable x θ₁) β)) by definable),
          mem_repl (show T₁ (fun β => succ (app (vTowerTable x θ₂) β)) by definable)]
      exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (ih β hβ (o2.mem_trans hu2 hβ)))⟩,
             fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (ih β hβ (o2.mem_trans hu2 hβ))).symm⟩⟩
    rw [hrepl]

theorem vTower_zero (x : V) : vTower x ∅ = x := by
  rw [vTower, vTowerTable_eq ord_empty.succ (self_mem_succ ∅), vTowerStep, ifSet_pos rfl]

theorem vTower_pos_eq {x α : V} (oα : Ord α) (hne : α ≠ ∅) :
    vTower x α = un (repl α (fun β => succ (vTower x β))) := by
  rw [vTower, vTowerTable_eq oα.succ (self_mem_succ α), vTowerStep, ifSet_neg hne]
  have d1 : T₁ (fun β : V => succ (app (vTowerTable x (succ α)) β)) := by definable
  have d2 : T₁ (fun β : V => succ (vTower x β)) := by unfold vTower vTowerTable vTowerStep; definable
  have hrepl : repl α (fun β => succ (app (vTowerTable x (succ α)) β)) =
      repl α (fun β => succ (vTower x β)) := by
    apply ext; intro z
    rw [mem_repl d1, mem_repl d2]
    have he : ∀ β, β ∈ α → app (vTowerTable x (succ α)) β = vTower x β := fun β hβ =>
      vTowerTable_agree oα.succ (oα.mem hβ).succ (mem_succ.mpr (.inl hβ)) (self_mem_succ β)
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (he β hβ))⟩,
           fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg succ (he β hβ)).symm⟩⟩
  rw [hrepl]

theorem mem_vTower_pos_iff {x α z : V} (oα : Ord α) (hne : α ≠ ∅) :
    z ∈ vTower x α ↔ ∃ β, β ∈ α ∧ (z ∈ vTower x β ∨ z = vTower x β) := by
  rw [vTower_pos_eq oα hne, mem_un]
  have d : T₁ (fun β : V => succ (vTower x β)) := by unfold vTower vTowerTable vTowerStep; definable
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_repl d).mp hw
    exact ⟨β, hβ, mem_succ.mp hzw⟩
  · rintro ⟨β, hβ, h⟩
    exact ⟨succ (vTower x β), (mem_repl d).mpr ⟨β, hβ, rfl⟩, mem_succ.mpr h⟩

theorem vTower_props (x : V) {α : V} (oα : Ord α) :
    x ⊆ vTower x α ∧
    (∀ β, β ∈ α → vTower x β ∈ vTower x α ∧ vTower x β ⊆ vTower x α) ∧
    (∀ z, z ∈ vTower x α → z ∈ x ∨ ∃ β, β ∈ α ∧ z = vTower x β) := by
  refine oα.succ.induction
    (fun γ => x ⊆ vTower x γ ∧
      (∀ β, β ∈ γ → vTower x β ∈ vTower x γ ∧ vTower x β ⊆ vTower x γ) ∧
      (∀ z, z ∈ vTower x γ → z ∈ x ∨ ∃ β, β ∈ γ ∧ z = vTower x β))
    (by unfold vTower vTowerTable vTowerStep; definable) ?_ α (self_mem_succ α)
  intro γ hγ ih
  have oγ := oα.succ.mem hγ
  by_cases h0 : γ = ∅
  · subst h0
    rw [vTower_zero]
    exact ⟨fun _ h => h, fun _ h => (not_mem_empty _ h).elim, fun _ h => .inl h⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨β, hβ⟩ : ∃ β, β ∈ γ := by
        have h0γ : (∅ : V) ∈ γ := by
          rcases ord_empty.trichotomy oγ with h | h | h
          · exact h
          · exact (h0 h.symm).elim
          · exact (not_mem_empty _ h).elim
        exact ⟨∅, h0γ⟩
      exact (mem_vTower_pos_iff oγ h0).mpr ⟨β, hβ, .inl ((ih β hβ).1 z hz)⟩
    · intro β hβ
      refine ⟨(mem_vTower_pos_iff oγ h0).mpr ⟨β, hβ, .inr rfl⟩, fun z hz => ?_⟩
      exact (mem_vTower_pos_iff oγ h0).mpr ⟨β, hβ, .inl hz⟩
    · intro z hz
      obtain ⟨β, hβ, h1 | rfl⟩ := (mem_vTower_pos_iff oγ h0).mp hz
      · rcases (ih β hβ).2.2 z h1 with hzx | ⟨η, hηβ, rfl⟩
        · exact .inl hzx
        · exact .inr ⟨η, oγ.mem_trans hβ hηβ, rfl⟩
      · exact .inr ⟨β, hβ, rfl⟩

theorem vTower_succ (x : V) {α : V} (oα : Ord α) : vTower x (succ α) = succ (vTower x α) := by
  apply ext; intro z
  rw [mem_vTower_pos_iff oα.succ (neEmpty_of_mem (self_mem_succ α)), mem_succ]
  constructor
  · rintro ⟨β, hβ, h1 | rfl⟩
    · rcases mem_succ.mp hβ with hβα | rfl
      · exact .inl ((vTower_props x oα).2.1 β hβα |>.2 z h1)
      · exact .inl h1
    · rcases mem_succ.mp hβ with hβα | rfl
      · exact .inl ((vTower_props x oα).2.1 β hβα |>.1)
      · exact .inr rfl
  · rintro (h1 | rfl)
    · exact ⟨α, self_mem_succ α, .inl h1⟩
    · exact ⟨α, self_mem_succ α, .inr rfl⟩

/-- **Transfinite Birth-Level Theorem for `vLevel` & `vTower`:**
If `x ∉ A`, then for EVERY ordinal `ξ`, `vTower x ξ ∉ vLevel ξ A`! -/
theorem birth_level_vTower {A x α : V} (_hA : TransSet A) (oα : Ord α) (hx : x ∉ A) :
    ∀ ξ, ξ ∈ α → vTower x ξ ∉ vLevel ξ A := by
  refine oα.induction (fun ξ => vTower x ξ ∉ vLevel ξ A)
    (by unfold vTower vTowerTable vTowerStep vLevel vLevelTable vLevelStep; definable) ?_
  intro ξ hξ ih hmem
  have oξ := oα.mem hξ
  by_cases h0 : ξ = ∅
  · subst h0; rw [vTower_zero, vLevel_zero] at hmem; exact hx hmem
  · obtain ⟨β, hβξ, hsub⟩ := (mem_vLevel_pos_iff oξ h0).mp hmem
    exact ih β hβξ (hsub _ ((vTower_props x oξ).2.1 β hβξ).1)

/-- Strict `∈`-linear well-order isomorphism via `Rank.lean`: if `(S, ∈)` is strictly linearly
ordered by `∈`, then there is an ordinal `γ` and an `∈`-order-isomorphism `g : γ → S`! -/
theorem exists_mem_ord_iso {S : V}
    (hlin : ∀ y, y ∈ S → ∀ z, z ∈ S → y ∈ z ∨ y = z ∨ z ∈ y) :
    ∃ γ g : V, Ord γ ∧ IsFun g γ S ∧
      (∀ a, a ∈ γ → ∀ b, b ∈ γ → a ∈ b → app g a ∈ app g b) ∧
      (∀ y, y ∈ S → ∃ a, a ∈ γ ∧ app g a = y) := by
  have wf : WFOn S (fun u v => u ∈ v) := mem_wfOn S
  have dR : D₂ (fun u v : V => u ∈ v) := by definable
  let r := rank S (fun u v => u ∈ v)
  let γ := repl S (app r)
  have hr_ord : ∀ y, y ∈ S → Ord (app r y) := fun y hy => wf.rankOrd dR hy
  have hr_lt : ∀ y, y ∈ S → ∀ z, z ∈ S → y ∈ z → app r y ∈ app r z :=
    fun y hy z hz hyz => wf.rank_lt dR hy hz hyz
  have hr_inj : ∀ y, y ∈ S → ∀ z, z ∈ S → app r y = app r z → y = z := by
    intro y hy z hz heq
    rcases hlin y hy z hz with h | h | h
    · exact (mem_not_self _ (heq ▸ hr_lt y hy z hz h)).elim
    · exact h
    · exact (mem_not_self _ (heq.symm ▸ hr_lt z hz y hy h)).elim
  have oγ : Ord γ := by
    constructor
    · intro a ha b hb
      obtain ⟨y, hy, rfl⟩ := (mem_repl (by definable)).mp ha
      obtain ⟨z, hz, hrz⟩ := wf.rank_below dR hy hb
      exact (mem_repl (by definable)).mpr ⟨z, hz, hrz.symm⟩
    · intro a ha
      obtain ⟨y, hy, rfl⟩ := (mem_repl (by definable)).mp ha
      exact (hr_ord y hy).1
  let F : V → V := fun a => desc (fun y => y ∈ S ∧ app r y = a)
  have dF : T₁ F := by unfold F; definable
  let g := graph γ F
  have hg_app : ∀ a, a ∈ γ → app g a ∈ S ∧ app r (app g a) = a := by
    intro a ha
    obtain ⟨y, hy, hry⟩ := (mem_repl (by definable)).mp ha
    have huniq : F a = y :=
      desc_eq (p := fun w => w ∈ S ∧ app r w = a) ⟨hy, hry.symm⟩
        (fun w ⟨hw, hrw⟩ => hr_inj w hw y hy (hrw.trans hry))
    rw [app_graph dF ha, huniq]
    exact ⟨hy, hry.symm⟩
  have hg_fun : IsFun g γ S := isFun_graph dF fun a ha => by
    have := (hg_app a ha).1; rwa [app_graph dF ha] at this
  refine ⟨γ, g, oγ, hg_fun, ?_, ?_⟩
  · intro a ha b hb hab
    have hga := (hg_app a ha).1
    have hgb := (hg_app b hb).1
    rcases hlin _ hga _ hgb with hlt | heq | hgt
    · exact hlt
    · have h1 := (hg_app a ha).2.symm.trans ((congrArg (app r) heq).trans (hg_app b hb).2)
      exact (mem_not_self a (h1 ▸ hab)).elim
    · have h2 := hr_lt _ hgb _ hga hgt
      rw [(hg_app a ha).2, (hg_app b hb).2] at h2
      exact (mem_asymm hab h2).elim
  · intro y hy
    have ha : app r y ∈ γ := (mem_repl (by definable)).mpr ⟨y, hy, rfl⟩
    refine ⟨app r y, ha, hr_inj _ (hg_app _ ha).1 y hy (hg_app _ ha).2⟩

/-- A limit ordinal strictly above all ordinals in `X`. -/
def limitAbove (X : V) : V :=
  un (repl (omega V) (fun n => app (omegaRec (aboveSet X) succ) n))

theorem limitAbove_spec (X : V) :
    LimOrd (limitAbove X) ∧ ∀ η, Ord η → η ∈ X → η ∈ limitAbove X := by
  have drec : T₁ (fun n => app (omegaRec (aboveSet X) succ) n) := by definable
  have ds : T₁ (succ (V := V)) := by definable
  have hord : ∀ n, n ∈ omega V → Ord (app (omegaRec (aboveSet X) succ) n) :=
    omega_induction _ (by definable)
      (by rw [omegaRec_zero ds]; exact ord_aboveSet X)
      (fun n hn ih => by rw [omegaRec_succ ds hn]; exact ih.succ)
  have hmem_iff : ∀ z, z ∈ limitAbove X ↔ ∃ n, n ∈ omega V ∧ z ∈ app (omegaRec (aboveSet X) succ) n := by
    intro z
    unfold limitAbove
    rw [mem_un]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨n, hn, rfl⟩ := (mem_repl drec).mp hw
      exact ⟨n, hn, hzw⟩
    · rintro ⟨n, hn, hzn⟩
      exact ⟨_, (mem_repl drec).mpr ⟨n, hn, rfl⟩, hzn⟩
  have oL : Ord (limitAbove X) := by
    constructor
    · intro u hu v hv
      obtain ⟨n, hn, hun⟩ := (hmem_iff u).mp hu
      exact (hmem_iff v).mpr ⟨n, hn, (hord n hn).1 u hun v hv⟩
    · intro u hu
      obtain ⟨n, hn, hun⟩ := (hmem_iff u).mp hu
      exact (hord n hn).2 u hun
  have h0_mem : aboveSet X ∈ limitAbove X := by
    refine (hmem_iff _).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, ?_⟩
    rw [omegaRec_succ ds empty_mem_omega, omegaRec_zero ds]
    exact self_mem_succ _
  have hpos : (∅ : V) ∈ limitAbove X := by
    have h0a : (∅ : V) ∈ aboveSet X := by
      rcases ord_empty.trichotomy (ord_aboveSet X) with h | h | h
      · exact h
      · exact (neEmpty_of_mem (self_mem_succ _) h.symm).elim
      · exact (not_mem_empty _ h).elim
    exact oL.mem_trans h0_mem h0a
  refine ⟨⟨oL, hpos, fun β hβ => ?_⟩, fun η oη hη => oL.mem_trans h0_mem (mem_aboveSet oη hη)⟩
  obtain ⟨n, hn, hβn⟩ := (hmem_iff β).mp hβ
  refine (hmem_iff (succ β)).mpr ⟨succ n, succ_mem_omega hn, ?_⟩
  rw [omegaRec_succ ds hn]
  have hle : succ β ⊆ app (omegaRec (aboveSet X) succ) n := fun z hz => by
    rcases mem_succ.mp hz with h | rfl
    · exact (hord n hn).mem_trans hβn h
    · exact hβn
  rcases ((oL.mem hβ).succ.subset_iff (hord n hn)).mp hle with hlt | heq
  · exact mem_succ.mpr (.inl hlt)
  · exact mem_succ.mpr (.inr heq)

/-- `V_α(A)`-Proto-Berkeley ordinal (using full first-order `Elementary`). -/
def VLevelProtoBerkeley (α δ : V) : Prop :=
  Ord δ ∧ ∀ A, TransSet A → δ ∈ A →
    ∃ q c, Elementary (vLevel α A) q ∧ CriticalAt q c ∧ c ∈ δ

/-! ### Transfinite Cumulative-Tower Pinning Hull `cumPinHull α δ p` -/

def cumTheta (α δ p : V) : V := limitAbove (vLevel α (singBase δ p))
def cumTail (α δ p : V) : V := repl (cumTheta α δ p) (fun ξ => vTower (singRoot δ p) ξ)
def cumPinHull (α δ p : V) : V :=
  bin (bin (singBase δ p) (up (singBase δ p) (singMid δ p))) (cumTail α δ p)

theorem mem_cumTail_iff {α δ p z : V} :
    z ∈ cumTail α δ p ↔ ∃ ξ, ξ ∈ cumTheta α δ p ∧ z = vTower (singRoot δ p) ξ := by
  unfold cumTail
  have d : T₁ (fun ξ => vTower (singRoot δ p) ξ) := by unfold vTower vTowerTable vTowerStep; definable
  rw [mem_repl d]

theorem mem_cumPinHull_iff {α δ p z : V} :
    z ∈ cumPinHull α δ p ↔
      z ∈ singBase δ p ∨ z = singBase δ p ∨ z = singMid δ p ∨ z ∈ cumTail α δ p := by
  unfold cumPinHull
  rw [mem_bin, mem_bin, mem_up]
  constructor
  · rintro ((h1 | h2 | h3) | h4)
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr h4))
  · rintro (h1 | h2 | h3 | h4)
    · exact .inl (.inl h1)
    · exact .inl (.inr (.inl h2))
    · exact .inl (.inr (.inr h3))
    · exact .inr h4

theorem cumPinHull_trans (α δ p : V) : TransSet (cumPinHull α δ p) := by
  have oθ : Ord (cumTheta α δ p) := (limitAbove_spec _).1.1
  intro x hx y hy
  rcases mem_cumPinHull_iff.mp hx with hB | hxB | hxM | hT
  · exact mem_cumPinHull_iff.mpr (.inl (singBase_trans δ p x hB y hy))
  · rw [hxB] at hy; exact mem_cumPinHull_iff.mpr (.inl hy)
  · rw [hxM] at hy
    rcases mem_up.mp hy with hy1 | hy2
    · rw [hy1]; exact mem_cumPinHull_iff.mpr (.inr (.inl rfl))
    · rw [hy2]; exact mem_cumPinHull_iff.mpr (.inl (singBase_parts δ p).2)
  · obtain ⟨ξ, hξ, hxT⟩ := mem_cumTail_iff.mp hT
    rw [hxT] at hy
    rcases (vTower_props (singRoot δ p) (oθ.mem hξ)).2.2 y hy with hyr | ⟨η, hηξ, rfl⟩
    · rcases mem_up.mp hyr with hy1 | hy2
      · rw [hy1]; exact mem_cumPinHull_iff.mpr (.inr (.inl rfl))
      · rw [hy2]; exact mem_cumPinHull_iff.mpr (.inr (.inr (.inl rfl)))
    · exact mem_cumPinHull_iff.mpr (.inr (.inr (.inr (mem_cumTail_iff.mpr ⟨η, oθ.mem_trans hξ hηξ, rfl⟩))))

theorem singRoot_mem_hull_vTower (δ p : V) {θ : V} (oθ : Ord θ) :
    ∀ ξ, ξ ∈ θ → singRoot δ p ∈ hull (vTower (singRoot δ p) ξ) := by
  refine oθ.induction (fun ξ => singRoot δ p ∈ hull (vTower (singRoot δ p) ξ))
    (by unfold vTower vTowerTable vTowerStep; definable) ?_
  intro ξ hξ _
  by_cases h0 : ξ = ∅
  · subst h0; rw [vTower_zero]; exact mem_own_hull _
  · have h0ξ : (∅ : V) ∈ ξ := by
      rcases ord_empty.trichotomy (oθ.mem hξ) with h | h | h
      · exact h
      · exact (h0 h.symm).elim
      · exact (not_mem_empty _ h).elim
    have hmem : vTower (singRoot δ p) ∅ ∈ vTower (singRoot δ p) ξ :=
      ((vTower_props (singRoot δ p) (oθ.mem hξ)).2.1 ∅ h0ξ).1
    rw [vTower_zero] at hmem
    exact trans_hull _ _ (mem_own_hull _) _ hmem

theorem cumPinHull_ord_cap (α δ p : V) :
    ∀ η, Ord η → η ∈ cumPinHull α δ p → η ∈ singBase δ p := by
  have oθ : Ord (cumTheta α δ p) := (limitAbove_spec _).1.1
  have hB_not_ord : ¬ Ord (singBase δ p) := by
    intro ho
    have h0 : op δ (up p p) ∈ singBase δ p := mem_own_hull _
    have htr : TransSet (op δ (up p p)) := ho.2 _ h0
    have h1 : up δ δ ∈ op δ (up p p) := mem_up.mpr (.inl rfl)
    have h2 : δ ∈ op δ (up p p) := htr _ h1 δ (mem_up.mpr (.inl rfl))
    have hdd : δ ∈ up δ δ := mem_up.mpr (.inl rfl)
    have hdp : δ ∈ up δ (up p p) := mem_up.mpr (.inl rfl)
    rcases mem_up.mp h2 with h | h
    · rw [← h] at hdd; exact mem_not_self δ hdd
    · rw [← h] at hdp; exact mem_not_self δ hdp
  intro η oη hη
  rcases mem_cumPinHull_iff.mp hη with hB | h1 | h2 | hT
  · exact hB
  · exact (hB_not_ord (h1 ▸ oη)).elim
  · exact (hB_not_ord (oη.mem (h2.symm ▸ mem_up.mpr (.inl rfl)))).elim
  · obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hT
    have hB_in : singBase δ p ∈ vTower (singRoot δ p) ξ :=
      (vTower_props (singRoot δ p) (oθ.mem hξ)).1 _ (mem_up.mpr (.inl rfl))
    exact (hB_not_ord (oη.mem hB_in)).elim

theorem succ_not_mem_cumPinHull_base_mid (α δ p : V) :
    succ (singBase δ p) ∉ cumPinHull α δ p ∧ succ (singMid δ p) ∉ cumPinHull α δ p := by
  have oθ : Ord (cumTheta α δ p) := (limitAbove_spec _).1.1
  have hB_in_M : singBase δ p ∈ singMid δ p := mem_up.mpr (.inl rfl)
  have hB_in_r : singBase δ p ∈ singRoot δ p := mem_up.mpr (.inl rfl)
  have hM_in_r : singMid δ p ∈ singRoot δ p := mem_up.mpr (.inr rfl)
  have hBp_ne : singBase δ p ≠ p := fun h => mem_not_self _ (h ▸ (singBase_parts δ p).2)
  have hBM_ne : singBase δ p ≠ singMid δ p := fun h => mem_not_self _ (h ▸ hB_in_M)
  have hδB : δ ∈ singBase δ p := (singBase_parts δ p).1
  have h0B : op δ (up p p) ∈ singBase δ p := mem_own_hull _
  have hddB : up δ δ ∈ singBase δ p := singBase_trans δ p _ h0B _ (mem_up.mpr (.inl rfl))
  have hδ_in_dd : δ ∈ up δ δ := mem_up.mpr (.inl rfl)
  have hδ_ne_dd : δ ≠ up δ δ := fun h => by rw [← h] at hδ_in_dd; exact mem_not_self δ hδ_in_dd
  constructor
  · intro h
    rcases mem_cumPinHull_iff.mp h with h1 | h2 | h3 | h4
    · exact mem_not_self _ (singBase_trans δ p _ h1 _ (self_mem_succ _))
    · exact mem_not_self _ (h2 ▸ self_mem_succ _)
    · change succ (singBase δ p) = up (singBase δ p) p at h3
      have hδ1 : δ ∈ up (singBase δ p) p := by rw [← h3]; exact mem_succ.mpr (.inl hδB)
      have hdd1 : up δ δ ∈ up (singBase δ p) p := by rw [← h3]; exact mem_succ.mpr (.inl hddB)
      have hδp : δ = p := (mem_up.mp hδ1).resolve_left (fun he => by rw [← he] at hδB; exact mem_not_self δ hδB)
      have hddp : up δ δ = p := (mem_up.mp hdd1).resolve_left (fun he => by rw [← he] at hddB; exact mem_not_self _ hddB)
      exact hδ_ne_dd (hδp.trans hddp.symm)
    · obtain ⟨ξ, hξ, heq⟩ := mem_cumTail_iff.mp h4
      have hroot : singRoot δ p ∈ hull (succ (singBase δ p)) :=
        heq ▸ singRoot_mem_hull_vTower δ p oθ ξ hξ
      have htr2 : TransSet (succ (succ (singBase δ p))) := fun x hx y hy => by
        rcases mem_succ.mp hx with hx1 | rfl
        · rcases mem_succ.mp hx1 with hx2 | rfl
          · exact mem_succ.mpr (.inl (mem_succ.mpr (.inl (singBase_trans δ p x hx2 y hy))))
          · exact mem_succ.mpr (.inl (mem_succ.mpr (.inl hy)))
        · exact mem_succ.mpr (.inl hy)
      have hr := hull_minimal htr2 (self_mem_succ (succ (singBase δ p))) _ hroot
      rcases mem_succ.mp hr with hr1 | hr2
      · rcases mem_succ.mp hr1 with hrB | hrEq
        · exact mem_asymm hB_in_r hrB
        · exact mem_not_self _ (hrEq ▸ hB_in_r)
      · have hm : singMid δ p ∈ succ (singBase δ p) := hr2 ▸ hM_in_r
        rcases mem_succ.mp hm with hmB | hmEq
        · exact mem_asymm hB_in_M hmB
        · exact hBM_ne hmEq.symm
  · intro h
    rcases mem_cumPinHull_iff.mp h with h1 | h2 | h3 | h4
    · have hM := singBase_trans δ p _ h1 _ (self_mem_succ _)
      exact mem_asymm hB_in_M hM
    · exact mem_asymm hB_in_M (h2 ▸ self_mem_succ _)
    · exact mem_not_self _ (h3 ▸ self_mem_succ _)
    · obtain ⟨ξ, hξ, heq⟩ := mem_cumTail_iff.mp h4
      have hp_in : p ∈ vTower (singRoot δ p) ξ := heq ▸ mem_succ.mpr (.inl (mem_up.mpr (.inr rfl)))
      rcases (vTower_props (singRoot δ p) (oθ.mem hξ)).2.2 p hp_in with hpr | ⟨η, hηξ, hpη⟩
      · rcases mem_up.mp hpr with h1 | h2
        · exact hBp_ne h1.symm
        · have hpM : p ∈ singMid δ p := mem_up.mpr (.inr rfl)
          rw [← h2] at hpM
          exact mem_not_self p hpM
      · have hBv : singBase δ p ∈ vTower (singRoot δ p) η :=
          (vTower_props (singRoot δ p) (oθ.mem (oθ.mem_trans hξ hηξ))).1 _ hB_in_r
        rw [← hpη] at hBv
        exact mem_asymm hBv (singBase_parts δ p).2

/-! ### Parameter-Free First-Order Formula Pinning `singRoot δ p` inside `vLevel α (cumPinHull α δ p)` -/

/-- `upSatF u a b`: `∀ w, w ∈ u ↔ w = a ∨ w = b`. -/
def upSatF {α : Type} (u a b : α) : Formula α :=
  Formula.all ((Formula.mem none (some u)).equiv
    ((Formula.eq none (some a)).or (Formula.eq none (some b))))

theorem upSatF_spec {M : V} {α : Type} (hM : TransSet M) {u a b : α} {v : α → V}
    (hu : v u ∈ M) (ha : v a ∈ M) (hb : v b ∈ M) :
    (upSatF u a b).sat M v ↔ v u = up (v a) (v b) := by
  simp only [upSatF, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext; intro w; rw [mem_up]
    by_cases hwM : w ∈ M
    · exact h w hwM
    · constructor
      · intro hwu; exact (hwM (hM _ hu w hwu)).elim
      · rintro (rfl | rfl)
        · exact (hwM ha).elim
        · exact (hwM hb).elim
  · intro heq w _; rw [heq, mem_up]

/-- `opMemSatF f a b`: `∃ p ∈ f, ∃ u v, u = {a,a} ∧ v = {a,b} ∧ p = {u,v}`. -/
def opMemSatF {α : Type} (f a b : α) : Formula α :=
  exSat ((Formula.mem none (some f)).and
    (exSat (exSat ((upSatF (some none) (some (some (some a))) (some (some (some a)))).and
      ((upSatF none (some (some (some a))) (some (some (some b)))).and
        (upSatF (some (some none)) (some none) none))))))

theorem opMemSatF_spec {M : V} {α : Type} (hM : TransSet M)
    (hup : ∀ x y, x ∈ M → y ∈ M → up x y ∈ M) {f a b : α} {v : α → V}
    (hf : v f ∈ M) (ha : v a ∈ M) (hb : v b ∈ M) :
    (opMemSatF f a b).sat M v ↔ op (v a) (v b) ∈ v f := by
  simp only [opMemSatF, Formula.sat_ex, Formula.sat, extendEnv]
  constructor
  · rintro ⟨p, hpM, hpf, u, huM, w, hwM, hu, hw, hp⟩
    let env := extendEnv (extendEnv (extendEnv v p) u) w
    have hu' := (upSatF_spec hM (u := some none) (a := some (some (some a))) (b := some (some (some a))) (v := env) huM ha ha).mp hu
    have hw' := (upSatF_spec hM (u := none) (a := some (some (some a))) (b := some (some (some b))) (v := env) hwM ha hb).mp hw
    have hp' := (upSatF_spec hM (u := some (some none)) (a := some none) (b := none) (v := env) hpM huM hwM).mp hp
    change u = up (v a) (v a) at hu'
    change w = up (v a) (v b) at hw'
    change p = up u w at hp'
    rw [hu', hw'] at hp'
    change p = op (v a) (v b) at hp'
    rw [← hp']; exact hpf
  · intro hop
    have huM : up (v a) (v a) ∈ M := hup _ _ ha ha
    have hwM : up (v a) (v b) ∈ M := hup _ _ ha hb
    have hpM : op (v a) (v b) ∈ M := hM _ hf _ hop
    refine ⟨op (v a) (v b), hpM, hop, up (v a) (v a), huM, up (v a) (v b), hwM, ?_, ?_, ?_⟩
    · exact (upSatF_spec hM (u := some none) (a := some (some (some a))) (b := some (some (some a)))
        (v := extendEnv (extendEnv (extendEnv v (op (v a) (v b))) (up (v a) (v a))) (up (v a) (v b))) huM ha ha).mpr rfl
    · exact (upSatF_spec hM (u := none) (a := some (some (some a))) (b := some (some (some b)))
        (v := extendEnv (extendEnv (extendEnv v (op (v a) (v b))) (up (v a) (v a))) (up (v a) (v b))) hwM ha hb).mpr rfl
    · exact (upSatF_spec hM (u := some (some none)) (a := some none) (b := none)
        (v := extendEnv (extendEnv (extendEnv v (op (v a) (v b))) (up (v a) (v a))) (up (v a) (v b))) hpM huM hwM).mpr rfl

/-- `succEqF z y`: `∀ w, w ∈ z ↔ w ∈ y ∨ w = y`. -/
def succEqF {α : Type} (z y : α) : Formula α :=
  Formula.all ((Formula.mem none (some z)).equiv
    ((Formula.mem none (some y)).or (Formula.eq none (some y))))

theorem succEqF_spec {M : V} {α : Type} (hM : TransSet M) {z y : α} {v : α → V}
    (hz : v z ∈ M) (hy : v y ∈ M) :
    (succEqF z y).sat M v ↔ v z = succ (v y) := by
  simp only [succEqF, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext; intro w; rw [mem_succ]
    by_cases hwM : w ∈ M
    · exact h w hwM
    · constructor
      · intro hwz; exact (hwM (hM _ hz w hwz)).elim
      · rintro (hwy | rfl)
        · exact (hwM (hM _ hy w hwy)).elim
        · exact (hwM hy).elim
  · intro heq w _; rw [heq, mem_succ]

/-- `hasOrdIsoF S`: `∃ γ, ∃ f, Ord γ ∧ f is an ∈-order-isomorphism from γ onto S`. -/
def hasOrdIsoF {α : Type} (S : α) : Formula α :=
  let tot : Formula (Option (Option α)) :=
    Formula.all <| Formula.imp (Formula.mem none (some (some none))) <|
      exSat <| (Formula.mem none (some (some (some (some S))))).and
        (opMemSatF (some (some none)) (some none) none)
  let uniq : Formula (Option (Option α)) :=
    Formula.all <| Formula.imp (Formula.mem none (some (some none))) <|
      Formula.all <| Formula.imp (Formula.mem none (some (some (some (some S))))) <|
        Formula.all <| Formula.imp (Formula.mem none (some (some (some (some (some S)))))) <|
          Formula.imp (opMemSatF (some (some (some none))) (some (some none)) (some none)) <|
            Formula.imp (opMemSatF (some (some (some none))) (some (some none)) none) <|
              Formula.eq (some none) none
  let inc : Formula (Option (Option α)) :=
    Formula.all <| Formula.imp (Formula.mem none (some (some none))) <|
      Formula.all <| Formula.imp (Formula.mem none (some (some (some none)))) <|
        Formula.all <| Formula.imp (Formula.mem none (some (some (some (some (some S)))))) <|
          Formula.all <| Formula.imp (Formula.mem none (some (some (some (some (some (some S))))))) <|
            Formula.imp (Formula.mem (some (some (some none))) (some (some none))) <|
              Formula.imp (opMemSatF (some (some (some (some none)))) (some (some (some none))) (some none)) <|
                Formula.imp (opMemSatF (some (some (some (some none)))) (some (some none)) none) <|
                  Formula.mem (some none) none
  let surj : Formula (Option (Option α)) :=
    Formula.all <| Formula.imp (Formula.mem none (some (some (some S)))) <|
      exSat <| (Formula.mem none (some (some (some none)))).and
        (opMemSatF (some (some none)) none (some none))
  exSat (exSat ((ordSatF (some none)).and (tot.and (uniq.and (inc.and surj)))))

/-- Semantic specification of `hasOrdIsoF S` over a transitive, `up`-closed `M`. -/
theorem hasOrdIsoF_spec {M : V} {α : Type} (hM : TransSet M)
    (hup : ∀ x y, x ∈ M → y ∈ M → up x y ∈ M) {S : α} {v : α → V} (hSM : v S ∈ M) :
    (hasOrdIsoF S).sat M v ↔
      ∃ γ f, γ ∈ M ∧ f ∈ M ∧ Ord γ ∧
        (∀ a, a ∈ γ → ∃ y, y ∈ v S ∧ op a y ∈ f) ∧
        (∀ a, a ∈ γ → ∀ y₁, y₁ ∈ v S → ∀ y₂, y₂ ∈ v S → op a y₁ ∈ f → op a y₂ ∈ f → y₁ = y₂) ∧
        (∀ a, a ∈ γ → ∀ b, b ∈ γ → ∀ y₁, y₁ ∈ v S → ∀ y₂, y₂ ∈ v S →
          a ∈ b → op a y₁ ∈ f → op b y₂ ∈ f → y₁ ∈ y₂) ∧
        (∀ y, y ∈ v S → ∃ a, a ∈ γ ∧ op a y ∈ f) := by
  simp only [hasOrdIsoF, Formula.sat_ex, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨γ, hγM, f, hfM, hoγ, htot, huniq, hinc, hsurj⟩
    refine ⟨γ, f, hγM, hfM, (ordSatF_spec hM hγM).mp hoγ, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have haM := hM _ hγM _ ha
      obtain ⟨y, hyM, hyS, hop⟩ := htot a haM ha
      exact ⟨y, hyS, (opMemSatF_spec hM hup hfM haM hyM).mp hop⟩
    · intro a ha y₁ hy₁ y₂ hy₂ hop₁ hop₂
      have haM := hM _ hγM _ ha
      have hy₁M := hM _ hSM _ hy₁
      have hy₂M := hM _ hSM _ hy₂
      exact huniq a haM ha y₁ hy₁M hy₁ y₂ hy₂M hy₂
        ((opMemSatF_spec hM hup hfM haM hy₁M).mpr hop₁)
        ((opMemSatF_spec hM hup hfM haM hy₂M).mpr hop₂)
    · intro a ha b hb y₁ hy₁ y₂ hy₂ hab hop₁ hop₂
      have haM := hM _ hγM _ ha
      have hbM := hM _ hγM _ hb
      have hy₁M := hM _ hSM _ hy₁
      have hy₂M := hM _ hSM _ hy₂
      exact hinc a haM ha b hbM hb y₁ hy₁M hy₁ y₂ hy₂M hy₂ hab
        ((opMemSatF_spec hM hup hfM haM hy₁M).mpr hop₁)
        ((opMemSatF_spec hM hup hfM hbM hy₂M).mpr hop₂)
    · intro y hy
      have hyM := hM _ hSM _ hy
      obtain ⟨a, haM, haγ, hop⟩ := hsurj y hyM hy
      exact ⟨a, haγ, (opMemSatF_spec hM hup hfM haM hyM).mp hop⟩
  · rintro ⟨γ, f, hγM, hfM, hoγ, htot, huniq, hinc, hsurj⟩
    refine ⟨γ, hγM, f, hfM, (ordSatF_spec hM hγM).mpr hoγ, ?_, ?_, ?_, ?_⟩
    · intro a haM ha
      obtain ⟨y, hyS, hop⟩ := htot a ha
      have hyM := hM _ hSM _ hyS
      exact ⟨y, hyM, hyS, (opMemSatF_spec hM hup hfM haM hyM).mpr hop⟩
    · intro a haM ha y₁ hy₁M hy₁ y₂ hy₂M hy₂ hop₁ hop₂
      exact huniq a ha y₁ hy₁ y₂ hy₂
        ((opMemSatF_spec hM hup hfM haM hy₁M).mp hop₁)
        ((opMemSatF_spec hM hup hfM haM hy₂M).mp hop₂)
    · intro a haM ha b hbM hb y₁ hy₁M hy₁ y₂ hy₂M hy₂ hab hop₁ hop₂
      exact hinc a ha b hb y₁ hy₁ y₂ hy₂ hab
        ((opMemSatF_spec hM hup hfM haM hy₁M).mp hop₁)
        ((opMemSatF_spec hM hup hfM hbM hy₂M).mp hop₂)
    · intro y hyM hy
      obtain ⟨a, haγ, hop⟩ := hsurj y hy
      have haM := hM _ hγM _ haγ
      exact ⟨a, haM, haγ, (opMemSatF_spec hM hup hfM haM hyM).mpr hop⟩

/-- Parameter-free transfinite tower predicate `Φ_lim(x)` in `vLevel α A`:
`∃ S`, `x ∈ S`, `(S, ∈)` strictly linear with min `x`, closed under `succ`, every `y ∈ S` has
`x ⊆ y ⊆ x ∪ S`, and `¬ hasOrdIsoF S`! -/
def phiLimF {α : Type} (x : α) : Formula α :=
  exSat (
    (Formula.mem (some x) none).and (
    (Formula.all ((Formula.mem none (some none)).imp
      (Formula.all ((Formula.mem none (some (some none))).imp
        ((Formula.mem (some none) none).or
          ((Formula.eq (some none) none).or (Formula.mem none (some none)))))))).and (
    (Formula.all ((Formula.mem none (some none)).imp
      ((Formula.eq none (some (some x))).or (Formula.mem (some (some x)) none)))).and (
    (Formula.all ((Formula.mem none (some none)).imp
      (exSat ((Formula.mem none (some (some none))).and (succEqF none (some none)))))).and (
    (Formula.all ((Formula.mem none (some none)).imp
      ((subSatF (some (some x)) none).and
        (Formula.all ((Formula.mem none (some none)).imp
          ((Formula.mem none (some (some (some x)))).or (Formula.mem none (some (some none))))))))).and
    (hasOrdIsoF none).neg)))))

/-- Semantic unpacking of `phiLimF x` over a transitive `up`-closed `M`. -/
theorem phiLimF_spec {M : V} {α : Type} (hM : TransSet M)
    (hup : ∀ a b, a ∈ M → b ∈ M → up a b ∈ M) {x : α} {v : α → V} (hxM : v x ∈ M) :
    (phiLimF x).sat M v ↔
      ∃ S, S ∈ M ∧ v x ∈ S ∧
        (∀ y, y ∈ S → ∀ z, z ∈ S → y ∈ z ∨ y = z ∨ z ∈ y) ∧
        (∀ y, y ∈ S → y = v x ∨ v x ∈ y) ∧
        (∀ y, y ∈ S → succ y ∈ S) ∧
        (∀ y, y ∈ S → v x ⊆ y ∧ ∀ w, w ∈ y → w ∈ v x ∨ w ∈ S) ∧
        ¬ (hasOrdIsoF (α := Unit) ()).sat M (fun _ => S) := by
  simp only [phiLimF, Formula.sat_ex, Formula.sat, Formula.sat_imp, Formula.sat_or, extendEnv]
  constructor
  · rintro ⟨S, hSM, hxS, hlin, hmin, hsc, hsub, hno⟩
    refine ⟨S, hSM, hxS,
      fun y hy z hz => hlin y (hM S hSM y hy) hy z (hM S hSM z hz) hz,
      fun y hy => hmin y (hM S hSM y hy) hy,
      fun y hy => ?_,
      fun y hy => ?_,
      fun hbad => hno ?_⟩
    · have hyM := hM S hSM y hy
      obtain ⟨z, hzM, hzS, hzeq⟩ := hsc y hyM hy
      have heq := (succEqF_spec hM (z := none) (y := some none)
        (v := extendEnv (extendEnv (extendEnv v S) y) z) hzM hyM).mp hzeq
      exact heq ▸ hzS
    · have hyM := hM S hSM y hy
      obtain ⟨h1, h2⟩ := hsub y hyM hy
      exact ⟨(subSatF_spec hM (x := some (some x)) (y := none)
        (v := extendEnv (extendEnv v S) y) hxM).mp h1,
        fun w hwy => h2 w (hM y hyM w hwy) hwy⟩
    · exact (hasOrdIsoF_spec hM hup (S := none) (v := extendEnv v S) hSM).mpr
        ((hasOrdIsoF_spec hM hup (S := ()) (v := fun _ : Unit => S) hSM).mp hbad)
  · rintro ⟨S, hSM, hxS, hlin, hmin, hsc, hsub, hno⟩
    refine ⟨S, hSM, hxS,
      fun y _ hy z _ hz => hlin y hy z hz,
      fun y _ hy => hmin y hy,
      fun y hyM hy => ?_,
      fun y hyM hy => ?_,
      fun hbad => hno ?_⟩
    · have hsS := hsc y hy
      have hsM := hM S hSM _ hsS
      exact ⟨succ y, hsM, hsS, (succEqF_spec hM (z := none) (y := some none)
        (v := extendEnv (extendEnv (extendEnv v S) y) (succ y)) hsM hyM).mpr rfl⟩
    · exact ⟨(subSatF_spec hM (x := some (some x)) (y := none)
        (v := extendEnv (extendEnv v S) y) hxM).mpr (hsub y hy).1,
        fun w _ hwy => (hsub y hy).2 w hwy⟩
    · exact (hasOrdIsoF_spec hM hup (S := ()) (v := fun _ : Unit => S) hSM).mpr
        ((hasOrdIsoF_spec hM hup (S := none) (v := extendEnv v S) hSM).mp hbad)

/-- `Root_lim(x)`: `Φ_lim(x) ∧ ¬ ∃ y ∈ x, Φ_lim(y)`. -/
def rootLimF {α : Type} (x : α) : Formula α :=
  (phiLimF x).and (exSat ((Formula.mem none (some x)).and (phiLimF none))).neg

theorem rootLimF_spec {M : V} {α : Type} (hM : TransSet M)
    (hup : ∀ a b, a ∈ M → b ∈ M → up a b ∈ M) {x : α} {v : α → V} (hxM : v x ∈ M) :
    (rootLimF x).sat M v ↔
      (phiLimF ()).sat M (fun _ : Unit => v x) ∧
      ¬ ∃ y, y ∈ v x ∧ (phiLimF ()).sat M (fun _ : Unit => y) := by
  simp only [rootLimF, Formula.sat, Formula.sat_ex, extendEnv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(phiLimF_spec hM hup (x := ()) (v := fun _ : Unit => v x) hxM).mpr
        ((phiLimF_spec hM hup (x := x) (v := v) hxM).mp h1), ?_⟩
    rintro ⟨y, hyx, hpy⟩
    have hyM := hM _ hxM y hyx
    exact h2 ⟨y, hyM, hyx, (phiLimF_spec hM hup (x := none) (v := extendEnv v y) hyM).mpr
      ((phiLimF_spec hM hup (x := ()) (v := fun _ : Unit => y) hyM).mp hpy)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(phiLimF_spec hM hup (x := x) (v := v) hxM).mpr
        ((phiLimF_spec hM hup (x := ()) (v := fun _ : Unit => v x) hxM).mp h1), ?_⟩
    rintro ⟨y, hyM, hyx, hpy⟩
    exact h2 ⟨y, hyx, (phiLimF_spec hM hup (x := ()) (v := fun _ : Unit => y) hyM).mpr
      ((phiLimF_spec hM hup (x := none) (v := extendEnv v y) hyM).mp hpy)⟩

/-- `Θ_lim(x)` uniquely defining `singRoot δ p` inside `vLevel α (cumPinHull α δ p)`. -/
def thetaLimF : Formula Unit :=
  (rootLimF ()).and
    (exSat ((Formula.mem none (some ())).and
      ((transSatF none).and
        (Formula.all ((rootLimF none).imp
          ((Formula.mem none (some none)).or (Formula.eq none (some (some ())))))))))

/-- Every `Elementary (vLevel α (cumPinHull α δ p)) q` (for ANY limit ordinal `α > 0`)
MUST fix `singRoot δ p` and `p`! -/
theorem Elementary.vLevel_cumPinHull_fixes {α δ p q : V} (hα : LimOrd α)
    (eq : Elementary (vLevel α (cumPinHull α δ p)) q) :
    app q (singRoot δ p) = singRoot δ p ∧ app q p = p := by
  let A := cumPinHull α δ p
  let M := vLevel α A
  have hA : TransSet A := cumPinHull_trans α δ p
  have hM : TransSet M := vLevel_trans hA hα.1
  have hupM : ∀ a b, a ∈ M → b ∈ M → up a b ∈ M := by
    intro a b ha hb
    obtain ⟨β₁, hβ₁, ha₁⟩ := (mem_vLevel_limit_iff hA hα).mp ha
    obtain ⟨β₂, hβ₂, hb₂⟩ := (mem_vLevel_limit_iff hA hα).mp hb
    let β := bin β₁ β₂
    have hβ : β ∈ α := by
      dsimp only [β]
      rcases (hα.1.mem hβ₁).trichotomy (hα.1.mem hβ₂) with h | rfl | h
      · have : bin β₁ β₂ = β₂ := ext fun z => by
          rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h' => (hα.1.mem hβ₂).mem_trans h h') id, Or.inr⟩
        rw [this]; exact hβ₂
      · have : bin β₁ β₁ = β₁ := ext fun z => by rw [mem_bin, or_self]
        rw [this]; exact hβ₁
      · have : bin β₁ β₂ = β₁ := ext fun z => by
          rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h' => (hα.1.mem hβ₁).mem_trans h h'), Or.inl⟩
        rw [this]; exact hβ₁
    have haβ : a ∈ vLevel β A :=
      vLevel_mono_sub hA (hα.1.mem hβ₁) (hα.1.mem hβ) (fun _ h => mem_bin.mpr (.inl h)) _ ha₁
    have hbβ : b ∈ vLevel β A :=
      vLevel_mono_sub hA (hα.1.mem hβ₂) (hα.1.mem hβ) (fun _ h => mem_bin.mpr (.inr h)) _ hb₂
    refine (mem_vLevel_limit_iff hA hα).mpr ⟨succ β, hα.2.2 β hβ, ?_⟩
    rw [vLevel_succ hA (hα.1.mem hβ), mem_pow]
    intro z hz; rcases mem_up.mp hz with rfl | rfl <;> assumption
  have hsubA : A ⊆ M := fun x hx =>
    (mem_vLevel_limit_iff hA hα).mpr ⟨∅, hα.2.1, by rw [vLevel_zero]; exact hx⟩
  have hθ_spec := limitAbove_spec (vLevel α (singBase δ p))
  have hθ_lim : LimOrd (cumTheta α δ p) := hθ_spec.1
  have hBM_A : singBase δ p ∈ A := mem_cumPinHull_iff.mpr (.inr (.inl rfl))
  have hMid_A : singMid δ p ∈ A := mem_cumPinHull_iff.mpr (.inr (.inr (.inl rfl)))
  have hRoot_A : singRoot δ p ∈ A :=
    mem_cumPinHull_iff.mpr (.inr (.inr (.inr (mem_cumTail_iff.mpr ⟨∅, hθ_lim.2.1, (vTower_zero _).symm⟩))))
  have hB_M : singBase δ p ∈ M := hsubA _ hBM_A
  have hMid_M : singMid δ p ∈ M := hsubA _ hMid_A
  have hRoot_M : singRoot δ p ∈ M := hsubA _ hRoot_A
  have hTail_M : cumTail α δ p ∈ M := by
    refine (mem_vLevel_limit_iff hA hα).mpr ⟨succ ∅, hα.2.2 ∅ hα.2.1, ?_⟩
    rw [vLevel_succ hA ord_empty, vLevel_zero, mem_pow]
    intro z hz; exact mem_cumPinHull_iff.mpr (.inr (.inr (.inr hz)))
  -- Forward: `phiLimF` holds for `singRoot δ p` (witnessed by `cumTail α δ p`).
  have hPhi_u0 : (phiLimF ()).sat M (fun _ : Unit => singRoot δ p) := by
    rw [phiLimF_spec hM hupM (x := ()) (v := fun _ : Unit => singRoot δ p) hRoot_M]
    refine ⟨cumTail α δ p, hTail_M, mem_cumTail_iff.mpr ⟨∅, hθ_lim.2.1, (vTower_zero _).symm⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy z hz
      obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hy
      obtain ⟨η, hη, rfl⟩ := mem_cumTail_iff.mp hz
      rcases (hθ_lim.1.mem hξ).trichotomy (hθ_lim.1.mem hη) with h | rfl | h
      · exact .inl ((vTower_props (singRoot δ p) (hθ_lim.1.mem hη)).2.1 ξ h).1
      · exact .inr (.inl rfl)
      · exact .inr (.inr ((vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).2.1 η h).1)
    · intro y hy
      obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hy
      by_cases h0 : ξ = ∅
      · rw [h0, vTower_zero]; exact .inl rfl
      · have h0ξ : (∅ : V) ∈ ξ := by
          rcases ord_empty.trichotomy (hθ_lim.1.mem hξ) with h | h | h
          · exact h
          · exact (h0 h.symm).elim
          · exact (not_mem_empty _ h).elim
        exact .inr (by
          have := ((vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).2.1 ∅ h0ξ).1
          rwa [vTower_zero] at this)
    · intro y hy
      obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hy
      exact mem_cumTail_iff.mpr ⟨succ ξ, hθ_lim.2.2 ξ hξ, (vTower_succ _ (hθ_lim.1.mem hξ)).symm⟩
    · intro y hy
      obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hy
      have hp := vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)
      refine ⟨hp.1, fun w hw => ?_⟩
      rcases hp.2.2 w hw with h1 | ⟨η, hηξ, rfl⟩
      · exact .inl h1
      · exact .inr (mem_cumTail_iff.mpr ⟨η, hθ_lim.1.mem_trans hξ hηξ, rfl⟩)
    · intro hbad
      obtain ⟨γ, f, hγM, _, oγ, htot, huniq, hinc, hsurj⟩ := (hasOrdIsoF_spec hM hupM (S := ()) (v := fun _ : Unit => cumTail α δ p) hTail_M).mp hbad
      have hγ_lt_θ : γ ∈ cumTheta α δ p :=
        hθ_spec.2 γ oγ (ord_mem_vLevel_of_ord_cap (singBase_trans δ p) hα.1 (cumPinHull_ord_cap α δ p) γ oγ hγM)
      have hmatch : ∀ a, a ∈ γ → op a (vTower (singRoot δ p) a) ∈ f := by
        refine oγ.induction (fun a => op a (vTower (singRoot δ p) a) ∈ f)
          (by unfold vTower vTowerTable vTowerStep; definable) ?_
        intro a ha ih
        obtain ⟨y, hyT, hopy⟩ := htot a ha
        obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hyT
        have hξ_eq : ξ = a := by
          rcases (hθ_lim.1.mem hξ).trichotomy (oγ.mem ha) with hlt | heq | hgt
          · have hhop := ih ξ hlt
            have hmem := hinc ξ (oγ.mem_trans ha hlt) a ha _
              (mem_cumTail_iff.mpr ⟨ξ, hξ, rfl⟩) _ hyT hlt hhop hopy
            exact (mem_not_self _ hmem).elim
          · exact heq
          · have haθ : a ∈ cumTheta α δ p := hθ_lim.1.mem_trans hγ_lt_θ ha
            obtain ⟨b, hbγ, hopb⟩ := hsurj (vTower (singRoot δ p) a) (mem_cumTail_iff.mpr ⟨a, haθ, rfl⟩)
            rcases (oγ.mem hbγ).trichotomy (oγ.mem ha) with hba | hba_eq | hab
            · have hhopb := ih b hba
              have heqb := huniq b hbγ _ (mem_cumTail_iff.mpr ⟨b, hθ_lim.1.mem_trans hγ_lt_θ hbγ, rfl⟩)
                _ (mem_cumTail_iff.mpr ⟨a, haθ, rfl⟩) hhopb hopb
              have hlt_v := ((vTower_props (singRoot δ p) (oγ.mem ha)).2.1 b hba).1
              exact (mem_not_self _ (heqb ▸ hlt_v)).elim
            · rw [hba_eq] at hopb
              have heqy := huniq a ha _ (mem_cumTail_iff.mpr ⟨a, haθ, rfl⟩) _ hyT hopb hopy
              have hlt_v := ((vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).2.1 a hgt).1
              exact (mem_not_self _ (heqy ▸ hlt_v)).elim
            · have hlt_v := hinc a ha b hbγ _ hyT _ (mem_cumTail_iff.mpr ⟨a, haθ, rfl⟩) hab hopy hopb
              have hlt_v2 := ((vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).2.1 a hgt).1
              exact (mem_asymm hlt_v hlt_v2).elim
        exact hξ_eq ▸ hopy
      obtain ⟨a, haγ, hopa⟩ := hsurj (vTower (singRoot δ p) γ) (mem_cumTail_iff.mpr ⟨γ, hγ_lt_θ, rfl⟩)
      have heq := huniq a haγ _ (mem_cumTail_iff.mpr ⟨a, hθ_lim.1.mem_trans hγ_lt_θ haγ, rfl⟩)
        _ (mem_cumTail_iff.mpr ⟨γ, hγ_lt_θ, rfl⟩) (hmatch a haγ) hopa
      have hlt_v := ((vTower_props (singRoot δ p) oγ).2.1 a haγ).1
      exact mem_not_self _ (heq ▸ hlt_v)
  -- Backward: `phiLimF x` forces `x ∈ singBase δ p ∨ x ∈ cumTail α δ p`!
  have hPhi_mem : ∀ x, x ∈ M → (phiLimF ()).sat M (fun _ : Unit => x) →
      x ∈ singBase δ p ∨ x ∈ cumTail α δ p := by
    intro x hxM hpx
    obtain ⟨S, hSM, hxS, hlin, hmin, _, hsub, hno⟩ :=
      (phiLimF_spec hM hupM (x := ()) (v := fun _ : Unit => x) hxM).mp hpx
    obtain ⟨γ, g, oγ, hg_fun, hg_inc, hg_surj⟩ := exists_mem_ord_iso hlin
    have hg_eq : ∀ ξ, ξ ∈ γ → app g ξ = vTower x ξ := by
      refine oγ.induction (fun ξ => app g ξ = vTower x ξ)
        (by unfold vTower vTowerTable vTowerStep; definable) ?_
      intro ξ hξ ih
      have oξ := oγ.mem hξ
      have hgξS : app g ξ ∈ S := hg_fun.app hξ
      by_cases h0 : ξ = ∅
      · subst h0
        rw [vTower_zero]
        rcases hmin (app g ∅) hgξS with h | h
        · exact h
        · obtain ⟨a, haγ, hga⟩ := hg_surj x hxS
          rcases ord_empty.trichotomy (oγ.mem haγ) with hpos | rfl | hbad
          · exact (mem_asymm h (hg_inc ∅ hξ a haγ hpos |> fun h' => hga ▸ h')).elim
          · exact (mem_not_self _ (hga ▸ h)).elim
          · exact (not_mem_empty _ hbad).elim
      · apply ext; intro w
        rw [mem_vTower_pos_iff oξ h0]
        constructor
        · intro hw
          rcases (hsub _ hgξS).2 w hw with hwx | hwS
          · have h0ξ : (∅ : V) ∈ ξ := by
              rcases ord_empty.trichotomy oξ with h | h | h
              · exact h
              · exact (h0 h.symm).elim
              · exact (not_mem_empty _ h).elim
            exact ⟨∅, h0ξ, .inl (by rw [vTower_zero]; exact hwx)⟩
          · obtain ⟨η, hηγ, hgw⟩ := hg_surj w hwS
            have hηξ : η ∈ ξ := by
              rcases (oγ.mem hηγ).trichotomy oξ with hlt | rfl | hgt
              · exact hlt
              · exact (mem_not_self _ (hgw ▸ hw)).elim
              · exact (mem_asymm hw (hgw ▸ hg_inc ξ hξ η hηγ hgt)).elim
            exact ⟨η, hηξ, .inr (hgw.symm.trans (ih η hηξ))⟩
        · rintro ⟨η, hηξ, hw1 | hwr⟩
          · rcases (hsub _ (ih η hηξ ▸ hg_fun.app (oγ.mem_trans hξ hηξ))).2 w hw1 with hwx | hwS
            · exact (hsub _ hgξS).1 w hwx
            · obtain ⟨ζ, hζγ, hgw⟩ := hg_surj w hwS
              have hζη : ζ ∈ η := by
                rcases (oγ.mem hζγ).trichotomy (oξ.mem hηξ) with hlt | hζη_eq | hgt
                · exact hlt
                · rw [hζη_eq] at hgw
                  exact (mem_not_self _ ((hgw.symm.trans (ih η hηξ)) ▸ hw1)).elim
                · exact (mem_asymm hw1 (hgw ▸ ih η hηξ ▸ hg_inc η (oγ.mem_trans hξ hηξ) ζ hζγ hgt)).elim
              exact hgw ▸ hg_inc ζ hζγ ξ hξ (oξ.mem_trans hηξ hζη)
          · rw [hwr]
            exact ih η hηξ ▸ hg_inc η (oγ.mem_trans hξ hηξ) ξ hξ hηξ
    have hα_le_γ : α ⊆ γ := by
      rcases hα.1.trichotomy oγ with hlt | rfl | hgt
      · exact oγ.mem_subset hlt
      · exact fun _ h => h
      · exfalso
        obtain ⟨β, hβα, hSβ⟩ := (mem_vLevel_limit_iff hA hα).mp hSM
        let η := bin β γ
        have hηα : η ∈ α := by
          dsimp only [η]
          rcases (hα.1.mem hβα).trichotomy (hα.1.mem hgt) with h | rfl | h
          · have : bin β γ = γ := ext fun z => by
              rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h' => (hα.1.mem hgt).mem_trans h h') id, Or.inr⟩
            rw [this]; exact hgt
          · have : bin β β = β := ext fun z => by rw [mem_bin, or_self]
            rw [this]; exact hβα
          · have : bin β γ = β := ext fun z => by
              rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h' => (hα.1.mem hβα).mem_trans h h'), Or.inl⟩
            rw [this]; exact hβα
        have oη := hα.1.mem hηα
        have hγ_sub_η : γ ⊆ vLevel η A := fun z hz =>
          vLevel_mono_sub hA oγ oη (fun _ h => mem_bin.mpr (.inr h)) z (ord_sub_vLevel hA oγ z hz)
        have hγM : γ ∈ M := (mem_vLevel_limit_iff hA hα).mpr ⟨succ η, hα.2.2 η hηα, by
          rw [vLevel_succ hA oη, mem_pow]; exact hγ_sub_η⟩
        have hS_sub_η : S ⊆ vLevel η A := fun z hz =>
          vLevel_mono_sub hA (hα.1.mem hβα) oη (fun _ h => mem_bin.mpr (.inl h)) z
            (vLevel_trans hA (hα.1.mem hβα) S hSβ z hz)
        have hg_sub : g ⊆ vLevel (succ (succ η)) A := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := hg_fun.mem.mp hz
          have haη : a ∈ vLevel η A := hγ_sub_η a ha
          have hyη : app g a ∈ vLevel η A := hS_sub_η _ (hg_fun.app ha)
          have h1 : up a a ∈ vLevel (succ η) A := by
            rw [vLevel_succ hA oη, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact haη
          have h2 : up a (app g a) ∈ vLevel (succ η) A := by
            rw [vLevel_succ hA oη, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> assumption
          rw [vLevel_succ hA oη.succ, mem_pow]
          intro w hw; rcases mem_up.mp hw with rfl | rfl <;> assumption
        have hgM : g ∈ M := (mem_vLevel_limit_iff hA hα).mpr
          ⟨succ (succ (succ η)), hα.2.2 _ (hα.2.2 _ (hα.2.2 η hηα)), by
            rw [vLevel_succ hA oη.succ.succ, mem_pow]; exact hg_sub⟩
        apply hno
        rw [hasOrdIsoF_spec hM hupM (S := ()) (v := fun _ : Unit => S) hSM]
        refine ⟨γ, g, hγM, hgM, oγ,
          fun a ha => ⟨app g a, hg_fun.app ha, hg_fun.op_mem.mpr ⟨ha, rfl⟩⟩,
          fun a _ y₁ _ y₂ _ h1 h2 => (hg_fun.op_mem.mp h1).2.trans (hg_fun.op_mem.mp h2).2.symm,
          fun a ha b hb y₁ _ y₂ _ hab h1 h2 =>
            (hg_fun.op_mem.mp h1).2.symm ▸ (hg_fun.op_mem.mp h2).2.symm ▸ hg_inc a ha b hb hab,
          fun y hy => by
            obtain ⟨a, ha, hga⟩ := hg_surj y hy
            exact ⟨a, ha, hg_fun.op_mem.mpr ⟨ha, hga.symm⟩⟩⟩
    obtain ⟨β, hβα, hSβ⟩ := (mem_vLevel_limit_iff hA hα).mp hSM
    have hxA : x ∈ A := by
      apply Classical.byContradiction
      intro hnotA
      have hvβ : vTower x β ∈ vLevel β A :=
        vLevel_trans hA (hα.1.mem hβα) S hSβ _ (hg_eq β (hα_le_γ β hβα) ▸ hg_fun.app (hα_le_γ β hβα))
      exact birth_level_vTower hA hα.1 hnotA β hβα hvβ
    have hsxA : succ x ∈ A := by
      apply Classical.byContradiction
      intro hnotA
      have hshift : ∀ ξ, ξ ∈ α →
          vTower (succ x) ξ = vTower x (ifSet (ξ ∈ omega V) (succ ξ) ξ) := by
        refine hα.1.induction
          (fun ξ => vTower (succ x) ξ = vTower x (ifSet (ξ ∈ omega V) (succ ξ) ξ))
          (by unfold vTower vTowerTable vTowerStep; definable) ?_
        intro ξ hξ ih
        have oξ := hα.1.mem hξ
        by_cases hω : ξ ∈ omega V
        · rw [ifSet_pos hω]
          rcases omega_zero_or_succ hω with rfl | ⟨k, hk, rfl⟩
          · rw [vTower_zero, vTower_succ x ord_empty, vTower_zero]
          · have hkξ : k ∈ succ k := self_mem_succ k
            rw [vTower_succ (succ x) (ord_of_mem_omega hk), ih k hkξ, ifSet_pos hk,
              vTower_succ x (ord_of_mem_omega hk).succ]
        · rw [ifSet_neg hω]
          have hne0 : ξ ≠ ∅ := fun h => hω (h ▸ empty_mem_omega)
          have hωsub : omega V ⊆ ξ := by
            rcases ord_omega.trichotomy oξ with hlt | rfl | hgt
            · exact oξ.mem_subset hlt
            · exact fun _ h => h
            · exact (hω hgt).elim
          apply ext; intro z
          rw [mem_vTower_pos_iff oξ hne0, mem_vTower_pos_iff oξ hne0]
          constructor
          · rintro ⟨η, hηξ, hz⟩
            rw [ih η hηξ] at hz
            by_cases hηω : η ∈ omega V
            · rw [ifSet_pos hηω] at hz
              exact ⟨succ η, hωsub _ (succ_mem_omega hηω), hz⟩
            · rw [ifSet_neg hηω] at hz
              exact ⟨η, hηξ, hz⟩
          · rintro ⟨η, hηξ, hz⟩
            by_cases hηω : η ∈ omega V
            · rcases omega_zero_or_succ hηω with rfl | ⟨k, hk, rfl⟩
              · rw [vTower_zero] at hz
                refine ⟨∅, hωsub _ empty_mem_omega, ?_⟩
                rw [vTower_zero]; exact .inl (mem_succ.mpr hz)
              · refine ⟨k, hωsub _ hk, ?_⟩
                rw [ih k (hωsub _ hk), ifSet_pos hk]
                exact hz
            · refine ⟨η, hηξ, ?_⟩
              rw [ih η hηξ, ifSet_neg hηω]
              exact hz
      have hidx : ifSet (β ∈ omega V) (succ β) β ∈ α := by
        by_cases hβω : β ∈ omega V
        · rw [ifSet_pos hβω]; exact hα.2.2 β hβα
        · rw [ifSet_neg hβω]; exact hβα
      have hvβ : vTower (succ x) β ∈ vLevel β A := by
        rw [hshift β hβα]
        exact vLevel_trans hA (hα.1.mem hβα) S hSβ _
          (hg_eq _ (hα_le_γ _ hidx) ▸ hg_fun.app (hα_le_γ _ hidx))
      exact birth_level_vTower hA hα.1 hnotA β hβα hvβ
    rcases mem_cumPinHull_iff.mp hxA with hB | hxB | hxM | hT
    · exact .inl hB
    · rw [hxB] at hsxA; exact ((succ_not_mem_cumPinHull_base_mid α δ p).1 hsxA).elim
    · rw [hxM] at hsxA; exact ((succ_not_mem_cumPinHull_base_mid α δ p).2 hsxA).elim
    · exact .inr hT
  -- Characterize `rootLimF` in `M`!
  have hRoot_u0 : (rootLimF ()).sat M (fun _ : Unit => singRoot δ p) := by
    rw [rootLimF_spec hM hupM (x := ()) (v := fun _ : Unit => singRoot δ p) hRoot_M]
    refine ⟨hPhi_u0, ?_⟩
    rintro ⟨y, hyr, hpy⟩
    have hyM := hM _ hRoot_M y hyr
    rcases hPhi_mem y hyM hpy with hyB | hyT
    · rcases mem_up.mp hyr with hy1 | hy2
      · exact mem_not_self _ (hy1 ▸ hyB)
      · exact mem_asymm (mem_up.mpr (.inl rfl)) (hy2 ▸ hyB)
    · obtain ⟨ξ, hξ, hyξ⟩ := mem_cumTail_iff.mp hyT
      rw [hyξ] at hyr
      rcases mem_up.mp hyr with h1 | h2
      · have hB_in : singBase δ p ∈ vTower (singRoot δ p) ξ :=
          (vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).1 _ (mem_up.mpr (.inl rfl))
        rw [h1] at hB_in; exact mem_not_self _ hB_in
      · have hM_in : singMid δ p ∈ vTower (singRoot δ p) ξ :=
          (vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).1 _ (mem_up.mpr (.inr rfl))
        rw [h2] at hM_in; exact mem_not_self _ hM_in
  have hRoot_class : ∀ z, z ∈ M → (rootLimF ()).sat M (fun _ : Unit => z) →
      z ∈ singBase δ p ∨ z = singRoot δ p := by
    intro z hzM hrz
    rw [rootLimF_spec hM hupM (x := ()) (v := fun _ : Unit => z) hzM] at hrz
    rcases hPhi_mem z hzM hrz.1 with hB | hT
    · exact .inl hB
    · obtain ⟨ξ, hξ, rfl⟩ := mem_cumTail_iff.mp hT
      by_cases h0 : ξ = ∅
      · rw [h0, vTower_zero]; exact .inr rfl
      · exfalso
        apply hrz.2
        have h0ξ : (∅ : V) ∈ ξ := by
          rcases ord_empty.trichotomy (hθ_lim.1.mem hξ) with h | h | h
          · exact h
          · exact (h0 h.symm).elim
          · exact (not_mem_empty _ h).elim
        have hu0_in : singRoot δ p ∈ vTower (singRoot δ p) ξ := by
          have := ((vTower_props (singRoot δ p) (hθ_lim.1.mem hξ)).2.1 ∅ h0ξ).1
          rwa [vTower_zero] at this
        exact ⟨singRoot δ p, hu0_in, hPhi_u0⟩
  -- `singRoot δ p` is the UNIQUE witness of `thetaLimF` in `M`!
  have hsat_u0 : thetaLimF.sat M (fun _ : Unit => singRoot δ p) := by
    simp only [thetaLimF, Formula.sat, Formula.sat_ex, Formula.sat_imp, Formula.sat_or, extendEnv]
    refine ⟨hRoot_u0, singBase δ p, hB_M, mem_up.mpr (.inl rfl),
      (transSatF_spec hM hB_M).mpr (singBase_trans δ p), ?_⟩
    intro z hzM hrz
    have hrz' : (rootLimF ()).sat M (fun _ : Unit => z) := by
      have h1 := (rootLimF_spec hM hupM (x := none)
        (v := extendEnv (extendEnv (fun _ : Unit => singRoot δ p) (singBase δ p)) z) hzM).mp hrz
      exact (rootLimF_spec hM hupM (x := ()) (v := fun _ : Unit => z) hzM).mpr h1
    exact hRoot_class z hzM hrz'
  have hq_sat := (eq.2 thetaLimF (fun _ : Unit => singRoot δ p) (fun _ => hRoot_M)).mp hsat_u0
  have hqu0M : app q (singRoot δ p) ∈ M := eq.1.app hRoot_M
  have hq_u0 : app q (singRoot δ p) = singRoot δ p := by
    apply Classical.byContradiction
    intro hne
    simp only [thetaLimF, Formula.sat, Formula.sat_ex, Formula.sat_imp, Formula.sat_or, extendEnv] at hq_sat
    obtain ⟨hrq, a, haM, ha_in, _, hall⟩ := hq_sat
    have hq_in_B : app q (singRoot δ p) ∈ singBase δ p :=
      (hRoot_class _ hqu0M hrq).resolve_right hne
    have hru0' : (rootLimF none).sat M
        (extendEnv (extendEnv (fun _ : Unit => app q (singRoot δ p)) a) (singRoot δ p)) := by
      have h1 := (rootLimF_spec hM hupM (x := ()) (v := fun _ : Unit => singRoot δ p) hRoot_M).mp hRoot_u0
      exact (rootLimF_spec hM hupM (x := none)
        (v := extendEnv (extendEnv (fun _ : Unit => app q (singRoot δ p)) a) (singRoot δ p)) hRoot_M).mpr h1
    rcases hall (singRoot δ p) hRoot_M hru0' with hu0_a | heq_bad
    · have ha_B : a ∈ singBase δ p := singBase_trans δ p _ hq_in_B a ha_in
      have hu0_B : singRoot δ p ∈ singBase δ p := singBase_trans δ p a ha_B _ hu0_a
      exact mem_asymm (mem_up.mpr (.inl rfl)) hu0_B
    · exact hne heq_bad.symm
  -- Decode `app q p = p` identically to Section 2!
  have frag : Fragment M q := eq.fragment hM
  have hun1 : up (app q (singBase δ p)) (app q (singMid δ p)) = up (singBase δ p) (singMid δ p) := by
    have h1 := frag.unordered hRoot_M
    change app q (singRoot δ p) = up (app q (singBase δ p)) (app q (singMid δ p)) at h1
    rw [hq_u0] at h1
    exact h1.symm
  have hqB : app q (singBase δ p) = singBase δ p := by
    rcases up_eq_iff_parts hun1 with ⟨hB, _⟩ | ⟨hBM, hMB⟩
    · exact hB
    · have hmem := (frag.preserves hB_M hMid_M).mp (mem_up.mpr (.inl rfl))
      rw [hBM, hMB] at hmem
      exact (mem_asymm (mem_up.mpr (.inl rfl)) hmem).elim
  have hqMid : app q (singMid δ p) = singMid δ p := by
    rcases up_eq_iff_parts hun1 with ⟨_, hMid⟩ | ⟨hBM, _⟩
    · exact hMid
    · have hB_in_M : singBase δ p ∈ singMid δ p := mem_up.mpr (.inl rfl)
      exact (mem_not_self _ ((hqB.symm.trans hBM) ▸ hB_in_M)).elim
  have hun2 : up (app q (singBase δ p)) (app q p) = up (singBase δ p) p := by
    have h1 := frag.unordered hMid_M
    change app q (singMid δ p) = up (app q (singBase δ p)) (app q p) at h1
    rw [hqMid] at h1
    exact h1.symm
  rw [hqB] at hun2
  have hqp : app q p = p := by
    rcases up_eq_iff_parts hun2 with ⟨_, hp⟩ | ⟨hBp, _⟩
    · exact hp
    · exact (mem_not_self _ (hBp ▸ (singBase_parts δ p).2)).elim
  exact ⟨hq_u0, hqp⟩

/-- **HEADLINE THEOREM 1D (Transfinite Pure-`ZF` Refutation of `V_α(A)`-Proto-Berkeley):**
For EVERY nonzero limit ordinal `α`, NO ordinal `δ` satisfies
`∀ transitive A ∋ δ, ∃ q : V_α(A) ≺ V_α(A), crit(q) < δ`! -/
theorem no_vLevel_limit_proto_berkeley {α : V} (hα : LimOrd α) :
    ¬ ∃ δ : V, VLevelProtoBerkeley α δ := by
  rintro ⟨δ, oδ, hδ⟩
  have obtain_ctrl : ∀ {P : V → Prop}, Control P → ∃ q c, CriticalAt q c ∧ c ∈ δ ∧ P q := by
    intro P ⟨p, hp⟩
    let A := cumPinHull α δ p
    have hA := cumPinHull_trans α δ p
    have hM := vLevel_trans hA hα.1
    have hδA : δ ∈ A := mem_cumPinHull_iff.mpr (.inl (singBase_parts δ p).1)
    have hpM : p ∈ vLevel α A :=
      (mem_vLevel_limit_iff hA hα).mpr ⟨∅, hα.2.1, by
        rw [vLevel_zero]; exact mem_cumPinHull_iff.mpr (.inl (singBase_parts δ p).2)⟩
    obtain ⟨q, c, eq, cp, hc⟩ := hδ A hA hδA
    have hfix := (eq.vLevel_cumPinHull_fixes hα).2
    exact ⟨q, c, cp, hc, hp hM (eq.fragment hM) hpM hfix⟩
  apply no_twoCall_proto (V := V)
  refine ⟨δ, ⟨oδ, ?_⟩, ?_⟩
  · obtain ⟨q, c, cp, hc, hreq⟩ := obtain_ctrl (control_call1 δ)
    exact ⟨q, c, cp, hc, hreq⟩
  · intro h s _ _ _ _ _
    have ctrl := ((control_lower (succ h) (localRecord (succ h))).and
      (control_fixed h)).and (control_fixed s)
    obtain ⟨q, c, cp, hc, ⟨m, eqh⟩, eqs⟩ := obtain_ctrl ctrl
    exact ⟨q, c, cp, hc, m, eqh, eqs⟩

/-! ## Section 4: Empty-Pass Obstructions (`Z(κ, s) = ∅`, `Z(h, s) = ∅`) & Rank-`κ + ω` `L_ω(A')` Refutation -/

private theorem isV_trans_9A (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem elemEmb_isV_cap {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app e (cap x y) = cap (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = cap a b)
    (UP.isCap isV_trans_9A UT.last.old.old UT.last.old .last) hM hN ee hx hy hc).mp rfl

private theorem elemEmb_isV_diff {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hd : diff x y ∈ M) :
    app e (diff x y) = diff (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = diff a b)
    (UP.isDiff isV_trans_9A UT.last.old.old UT.last.old .last) hM hN ee hx hy hd).mp rfl

private theorem elemEmb_isV_fun {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ f a b => IsFun f a b)
    (UP.isFun isV_trans_9A UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

private theorem elemEmb_isV_opMem {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ x y f => op x y ∈ f)
    (UP.opMem isV_trans_9A UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

/-- One-step Ketonen-rank iteration `y ↦ kRank_κ(trace p κ y)` for a 1-extendible witness `p`. -/
def oneExtStep (κ p y : V) : V := app (kRank κ κ) (trace p κ y)

theorem oneExtStep_df {Γ : Ctx V} {k p y : Γ.I → V}
    (dk : DT Γ k) (dp : DT Γ p) (dy : DT Γ y) :
    DT Γ (fun i => oneExtStep (k i) (p i) (y i)) := by
  unfold oneExtStep; definable

/-- Canonical ordinal seed sequence `b : ω → H` associated with a 1-extendible witness `p` at `κ`. -/
def oneExtSeed (κ p : V) : V := omegaRec κ (oneExtStep κ p)

/-- Canonical `KW κ κ`-ultrafilter series `s : ω → KW κ κ` associated with `p` at `κ`. -/
def oneExtSeries (κ p : V) : V := graph (omega V) (fun n => trace p κ (app (oneExtSeed κ p) n))

/-- Coded subset `S* ⊆ P(κ)` collecting all `codeSubset n A` for `A ∈ oneExtSeries κ p (n)`. -/
def oneExtCodeSet (κ p : V) : V :=
  sep (pow κ) (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app (oneExtSeries κ p) n ∧ X = codeSubset n A)

/-- Singleton chain `{singIter x n : n ∈ ω}` starting at any `x`. -/
def singChain (x : V) : V := repl (omega V) (fun n => app (singIter x) n)

theorem mem_singChain_iff {x z : V} :
    z ∈ singChain x ↔ ∃ n, n ∈ omega V ∧ z = app (singIter x) n := by
  unfold singChain
  rw [mem_repl (show T₁ (fun n => app (singIter x) n) by unfold singIter; definable)]

/-- Minimal transitive rank-`< κ + ω` base `V_{κ+1} ∪ {singIter S* n : n ∈ ω}` above `V_{κ+1}`. -/
def oneExtSingBase (κ p : V) : V :=
  bin (vRank (succ κ)) (singChain (oneExtCodeSet κ p))

/-- `TraceLaws p κ κ` extracted cleanly from any 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}`. -/
theorem oneExt_traceLaws {κ H p : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    TraceLaws p κ κ := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hA_M : ∀ A, A ⊆ κ → A ∈ vRank (succ κ) := fun A hA =>
    (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
  have hf_M : ∀ f, IsFun f κ κ → f ∈ vRank (succ κ) := fun f hf =>
    (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hf.app hx))
  refine ⟨hpκ.symm ▸ oH, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact elemEmb_isV_cap hMκ hMH ep (hA_M A hA) (hA_M B hB) (hA_M _ (fun _ h => hA _ (mem_cap.mp h).1))
  · intro A hA
    exact elemEmb_isV_diff hMκ hMH ep hκM (hA_M A hA) (hA_M _ (fun _ h => (mem_diff.mp h).1))
  · intro f hf
    exact (elemEmb_isV_fun hMκ hMH ep (hf_M f hf) hκM hκM).mp hf
  · intro f g hf hg
    have hLM : less κ f g ∈ vRank (succ κ) := hA_M _ (fun _ h => (mem_less.mp h).1)
    have hpf : IsFun (app p f) (app p κ) (app p κ) := (elemEmb_isV_fun hMκ hMH ep (hf_M f hf) hκM hκM).mp hf
    have hpg : IsFun (app p g) (app p κ) (app p κ) := (elemEmb_isV_fun hMκ hMH ep (hf_M g hg) hκM hκM).mp hg
    let dL : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M i => IsLessRel M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.isLessRel isV_trans_9A UT.last.old.old.old UT.last.old.old UT.last.old .last
    let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
    have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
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
    obtain ⟨φ, hφ⟩ := dL.compile hn4
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more) (((((), κ), f), g), less κ f g) :=
      ((((InM.nil _ ()).more hκM).more (hf_M f hf)).more (hf_M g hg)).more hLM
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), app p κ), app p f), app p g), app p (less κ f g)) :=
      ((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app (hf_M f hf))).more (ep.1.app (hf_M g hg))).more (ep.1.app hLM)
    have hvM : ∀ k, v4 (((((), κ), f), g), less κ f g) k ∈ vRank (succ κ) := fun k => match k with
      | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hf_M f hf | ⟨2, _⟩ => hf_M g hg | ⟨3, _⟩ => hLM
    have hsat := (ep.2 φ _ hvM).mp ((hφ _ hMκ _ hiM).mpr
      ((isLessRel_iff hMκ.trans hκM (hf_M f hf) (hf_M g hg) hLM hf hg).mpr rfl))
    have hf4 : (fun k => app p (v4 (((((), κ), f), g), less κ f g) k)) =
        v4 (((((), app p κ), app p f), app p g), app p (less κ f g)) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hf4] at hsat
    exact (isLessRel_iff hMH.trans (ep.1.app hκM) (ep.1.app (hf_M f hf)) (ep.1.app (hf_M g hg))
      (ep.1.app hLM) hpf hpg).mp ((hφ _ hMH _ hiN).mp hsat)

/-- Structural specification of `oneExtSeed κ p` and `oneExtSeries κ p`. -/
theorem oneExt_props {κ H p : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    app (oneExtSeed κ p) ∅ = κ ∧
    (∀ n, n ∈ omega V → app (oneExtSeed κ p) n ∈ H) ∧
    (∀ n, n ∈ omega V → app (oneExtSeries κ p) n = trace p κ (app (oneExtSeed κ p) n)) ∧
    (∀ n, n ∈ omega V → app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (app (oneExtSeries κ p) n)) ∧
    (∀ n, n ∈ omega V → app (oneExtSeries κ p) n ∈ KW κ κ) ∧
    ListAt κ (oneExtSeries κ p) := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have htr_laws := oneExt_traceLaws oκ oH ep cp
  have hkrFun : IsFun (kRank κ κ) (KW κ κ) H := cκ.thin.bound oκ cH.thin oH hκH
  have htr_kw : ∀ y, y ∈ H → trace p κ y ∈ KW κ κ := fun y hy =>
    trace_mem_KW htr_laws (hpκ.symm ▸ hy) (fun bad => (mem_not_self κ bad).elim)
  have dF : T₁ (oneExtStep κ p) := fun {_ _} dy => oneExtStep_df (DT.par κ) (DT.par p) dy
  have hb0 : app (oneExtSeed κ p) ∅ = κ := omegaRec_zero dF
  have hb_in : ∀ n, n ∈ omega V → app (oneExtSeed κ p) n ∈ H :=
    omegaRec_closed dF hκH (fun y hy => hkrFun.app (htr_kw y hy))
  have hs_app : ∀ n, n ∈ omega V → app (oneExtSeries κ p) n = trace p κ (app (oneExtSeed κ p) n) :=
    fun n hn => app_graph (by unfold oneExtSeed oneExtStep; definable) hn
  have hb_step : ∀ n, n ∈ omega V →
      app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (app (oneExtSeries κ p) n) := fun n hn => by
    rw [hs_app n hn]; exact omegaRec_succ dF hn
  have hs_each : ∀ n, n ∈ omega V → app (oneExtSeries κ p) n ∈ KW κ κ := fun n hn => by
    rw [hs_app n hn]; exact htr_kw _ (hb_in n hn)
  have hs_list : ListAt κ (oneExtSeries κ p) :=
    isFun_graph (by unfold oneExtSeed oneExtStep; definable) fun n hn =>
      KW_sub κ κ _ (htr_kw _ (hb_in n hn))
  exact ⟨hb0, hb_in, hs_app, hb_step, hs_each, hs_list⟩

/-- **HEADLINE THEOREM 2A (General Empty-Pass Obstruction at 1-Extendible `κ`):**
For EVERY 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}` (`crit(p) = κ`), NO non-trivial
`Elementary (vRank κ) q` moving an ordinal below `κ` can pass `oneExtSeries κ p`!
Equivalently, `Z(κ, oneExtSeries κ p) = ∅` is a theorem of pure `ZF`. -/
theorem oneExtendible_empty_pass_obstruction_gen {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    {q x₀ : V} (eq : Elementary (vRank κ) q) (hx₀ : x₀ ∈ κ) (hmove : app q x₀ ≠ x₀) :
    ¬ Pass κ (oneExtSeries κ p) q := by
  intro hq_pass
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨hb0, hb_in, hs_app, hb_step, hs_each, hs_list⟩ := oneExt_props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  let s := oneExtSeries κ p
  let b := oneExtSeed κ p
  have hmv_ne : smallRowMoves κ (smallRecord κ) s ≠ ∅ :=
    neEmpty_of_mem (mem_smallRowMoves.mpr ⟨hx₀, q, mem_funcs.mpr eq.1, eq.smallRowGood cκ, hq_pass, hmove⟩)
  let x := first (smallRowMoves κ (smallRecord κ) s)
  have hx_mem : x ∈ smallRowMoves κ (smallRecord κ) s :=
    first_mem oκ (fun _ h => (mem_smallRowMoves.mp h).1) hmv_ne
  obtain ⟨hxκ, t, htF, htGood, htPass, htMoved⟩ := mem_smallRowMoves.mp hx_mem
  have htFun : IsFun t (vRank κ) (vRank κ) := mem_funcs.mp htF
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
  have hr_moves_x : app r x ≠ x := by
    have hxV : x ∈ vRank κ := ord_mem_vRank oκ hxκ
    have htxV : app t x ∈ vRank κ := ord_mem_vRank oκ (htGood.2.1 x hxκ).1
    have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hxV
    have htxM : app t x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ htxV
    have hop1 := (elemEmb_isV_opMem hMκ hMH ep htM hxM htxM).mp (htFun.op_mem.mpr ⟨hxV, rfl⟩)
    rw [hfixV x hxV, hfixV (app t x) htxV] at hop1
    have hrx_eq : app r x = app t x := (hrFun.op_mem.mp hop1).2.symm
    rw [hrx_eq]; exact htMoved
  have hr_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have hbn := hb_in n hn
    rcases (hrGood.2.1 (app b n) hbn).2 with heq | hlt
    · exact heq.symm
    · apply False.elim
      apply htPass n hn
      rw [hs_app n hn, mem_trace, hp_moved]
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hbn, hlt⟩⟩
  have hrκ : app r κ = κ := by
    have h0 := hr_seeds ∅ empty_mem_omega
    rwa [hb0] at h0
  obtain ⟨hrTests, hrResp⟩ := hrGood.2.2 cH κ hκH hrκ
  obtain ⟨hrD, hrList⟩ := hrTests cκ.thin
  have hr_sn : ∀ n, n ∈ omega V → app r (app s n) = app s n := fun n hn => by
    obtain ⟨hml, hrDkw, hkrEq⟩ := hrD (app s n) (hs_each n hn)
    have hrk_fix : app (kRank κ κ) (app r (app s n)) = app (kRank κ κ) (app s n) := by
      rw [← hkrEq, ← hb_step n hn]
      exact hr_seeds (succ n) (succ_mem_omega hn)
    exact fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml (hs_each n hn) hrDkw hrk_fix
  have hr_s : app r s = s := hrList s hs_list hr_sn
  have hop_row : op κ (smallMakeRow κ (smallRecord H)) ∈ smallRecord H :=
    (op_mem_smallRecord oH).mpr ⟨hκH, rfl⟩
  have hrow_eq : smallMakeRow κ (smallRecord H) = smallMakeRow κ (smallRecord κ) := by
    refine smallMakeRow_agree fun k hk R => ?_
    have hkH := oH.mem_trans hκH hk
    rw [op_mem_smallRecord oH, op_mem_smallRecord oκ]
    have hagr := smallRecord_agree oH oκ k hkH hk
    rw [smallRecord_eq oH hkH, smallRecord_eq oκ hk] at hagr
    rw [hagr]
    exact ⟨fun ⟨_, e⟩ => ⟨hk, e⟩, fun ⟨_, e⟩ => ⟨hkH, e⟩⟩
  have hop_x : op s x ∈ smallMakeRow κ (smallRecord H) := by
    rw [hrow_eq]
    have hfunR := smallMakeRow_isFun (h := κ) (G := smallRecord κ) oκ
    refine hfunR.op_mem.mpr ⟨mem_funcs.mpr hs_list, ?_⟩
    have df : T₁ (fun u => ifSet (smallRowMoves κ (smallRecord κ) u ≠ ∅)
        (first (smallRowMoves κ (smallRecord κ) u)) κ) := by definable
    rw [smallMakeRow, app_graph df (mem_funcs.mpr hs_list), ifSet_pos hmv_ne]
  exact hr_moves_x (hrResp s hs_list hr_s _ hop_row x hop_x hxκ)

/-- Exported critical-point form of the 1-extendible empty-pass obstruction (`Z(κ, s) = ∅`). -/
theorem oneExtendible_empty_pass_obstruction {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
      Pass κ (oneExtSeries κ p) q := by
  rintro ⟨q, c, eq, cqc, hcκ, hpass⟩
  exact oneExtendible_empty_pass_obstruction_gen oκ oH ep cp eq hcκ cqc.2.1 hpass

/-- **HEADLINE THEOREM 2B (General `TwoMaps` Empty-Pass Obstruction `Z(h, s) = ∅`):**
For EVERY `TwoMaps` fork `(h, d, e)` at `δ` and EVERY `TwinSeries h d e b s`, NO test map
`t ∈ testMaps h` with `LocalGood h t` moving an ordinal below `δ` can satisfy `Pass h s t`! -/
theorem twoMaps_empty_pass_obstruction {δ h d e b s : V}
    (od : Ord δ) (oh : Ord h) (dh : δ ∈ h)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (agree : ∀ z, z ∈ δ → app d z = app e z)
    (w : TwinSeries h d e b s) :
    ¬ ∃ t x, t ∈ testMaps h ∧ LocalGood h t ∧ Pass h s t ∧ x ∈ δ ∧ app t x ≠ x := by
  rintro ⟨t, x, ht, g, pass, hxδ, hmove⟩
  have hxh : x ∈ h := oh.mem_trans dh hxδ
  obtain ⟨hmem, hle⟩ := row_min oh w.list (mem_rowMoves.mpr ⟨hxh, t, ht, g, pass, hmove⟩)
  obtain ⟨hrh, t₀, ht₀, g₀, pass₀, hmove₀⟩ := mem_rowMoves.mp hmem
  have hrd : row h s ∈ δ := od.subset_mem (oh.mem hrh) hxδ hle
  have keep := w.fixes_move md me kl ht₀ g₀ pass₀ hrh
  rw [agree _ hrd] at keep
  have val := (me.2.2.2.2.2 t₀ ht₀ g₀).2.2 _ hrh
  have l := g₀.1 _ hrh
  have step := l.2.resolve_left (Ne.symm hmove₀)
  have strict := me.2.2.2.1 _ hrh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

/-! ### Restricting `Elementary M q` via Relativization to a Fixed Transitive Element `N ∈ M` -/

theorem sat_relativize_mem {T N : V} {α β : Type} (hT : TransSet T) (hNT : N ∈ T)
    (φ : Formula α) {v : α → V} {w : β → V} (m : β) (r : α → β)
    (em : w m = N) (er : ∀ a, w (r a) = v a) :
    (Bk.Audit.relativize φ m r).sat T w ↔ φ.sat N v := by
  induction φ generalizing β with
  | eq i j => simp only [Bk.Audit.relativize, Formula.sat, er]
  | mem i j => simp only [Bk.Audit.relativize, Formula.sat, er]
  | neg φ ih => exact not_congr (ih _ _ em er)
  | and φ ψ ih ik => exact and_congr (ih _ _ em er) (ik _ _ em er)
  | all φ ih =>
    simp only [Bk.Audit.relativize, Formula.sat, Formula.sat_imp, extendEnv, em]
    constructor
    · intro h x hxN
      have hxT : x ∈ T := hT N hNT x hxN
      exact (ih (v := extendEnv v x) (w := extendEnv w x) (some m) (Option.map r) em
        (fun a => match a with | none => rfl | some a => er a)).mp (h x hxT hxN)
    · intro h x _ hxN
      exact (ih (v := extendEnv v x) (w := extendEnv w x) (some m) (Option.map r) em
        (fun a => match a with | none => rfl | some a => er a)).mpr (h x hxN)

/-- Restrict any `Elementary T q` (with `T` transitive, `N ∈ T`, `app q N = N`) to `N`. -/
theorem Elementary.restrict_fixed_elem {T N q : V} (hT : TransSet T) (hNT : N ∈ T)
    (eq : Elementary T q) (hqN : app q N = N) :
    Elementary N (graph N (app q)) := by
  have dq : T₁ (app q) := by definable
  have fq : Fragment T q := eq.fragment hT
  have hcl : ∀ x, x ∈ N → app q x ∈ N := fun x hx => by
    rw [← hqN]
    exact (fq.preserves (hT N hNT x hx) hNT).mp hx
  have hq0_app : ∀ x, x ∈ N → app (graph N (app q)) x = app q x := fun _ hx => app_graph dq hx
  refine ⟨isFun_graph dq hcl, ?_⟩
  intro ι φ v hv
  have hvT : ∀ o, extendEnv v N o ∈ T := fun o => match o with
    | none => hNT
    | some i => hT N hNT (v i) (hv i)
  have h1 := sat_relativize_mem (T := T) (N := N) hT hNT φ (v := v) (w := extendEnv v N) none some rfl (fun _ => rfl)
  have h2 := sat_relativize_mem (T := T) (N := N) hT hNT φ (v := fun i => app (graph N (app q)) (v i))
    (w := extendEnv (fun i => app (graph N (app q)) (v i)) N) none some rfl (fun _ => rfl)
  have h3 := eq.2 (Bk.Audit.relativize φ none some) (extendEnv v N) hvT
  have hfun : (fun o => app q (extendEnv v N o)) =
      extendEnv (fun i => app (graph N (app q)) (v i)) N := by
    funext o; cases o with
    | none => exact hqN
    | some i => exact (hq0_app (v i) (hv i)).symm
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

/-- Restrict `Elementary (vRank H) q` with `app q κ = κ` (`κ ∈ H`) to `Elementary (vRank κ)`. -/
theorem Elementary.restrict_vRank {H κ q : V} (cH : ClosedRank H) (hκH : κ ∈ H)
    (eq : Elementary (vRank H) q) (hqκ : app q κ = κ) :
    Elementary (vRank κ) (graph (vRank κ) (app q)) := by
  have hM : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank cH.ord hκH
  have hVκM : vRank κ ∈ vRank H := vRank_mem_vRank cH.ord hκH
  have hqVκ : app q (vRank κ) = vRank κ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hM hM eq.toElemEmb hκM hVκM).mp
      ((isVRankM_iff hM (cH.ord.mem hκH) hκM hVκM).mpr rfl)
    rw [hqκ] at h1
    exact (isVRankM_iff hM (cH.ord.mem hκH) hκM (eq.1.app hVκM)).mp h1
  exact eq.restrict_fixed_elem (trans_vRank cH.ord) hVκM hqVκ

/-! ### Target 1E: Sharp Rank-`κ + ω` Refutation of `L_ω(A')` / `V_ω(A')` Above `V_{κ+1}` -/

theorem top_mem_of_KW {κ D : V} (hD : D ∈ KW κ κ) : κ ∈ D := by
  have u := ultra_of_mem_KW hD
  have hdiff : diff κ ∅ = κ := ext fun x => by
    rw [mem_diff]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩
  rw [← hdiff]
  exact (u.diff_iff (fun _ h => (not_mem_empty _ h).elim)).mpr u.not_empty

theorem codeSubset_top_not_mem_vRank {κ n : V} (cκ : ClosedRank κ) (hn : n ∈ omega V) :
    codeSubset n κ ∉ vRank κ := by
  intro hmem
  obtain ⟨β, hβκ, hsub⟩ := (mem_vRank_iff cκ.ord).mp hmem
  have hβ_ord : Ord β := cκ.ord.mem hβκ
  have hbin_in : bin β (omega V) ∈ κ := by
    rcases hβ_ord.trichotomy ord_omega with h | rfl | h
    · have : bin β (omega V) = omega V := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h' => ord_omega.mem_trans h h') id, Or.inr⟩
      rw [this]; exact cκ.omega_mem
    · have : bin (omega V) (omega V) = omega V := ext fun z => by rw [mem_bin, or_self]
      rw [this]; exact cκ.omega_mem
    · have : bin β (omega V) = β := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h' => hβ_ord.mem_trans h h'), Or.inl⟩
      rw [this]; exact hβκ
  let α := succ (bin β (omega V))
  have hακ : α ∈ κ := cκ.limit _ hbin_in
  have hα_not_ω : α ∉ omega V := by
    intro hαω
    have hω_in_α : omega V ∈ α := by
      rcases hβ_ord.trichotomy ord_omega with h | rfl | h
      · have : bin β (omega V) = omega V := ext fun z => by
          rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h' => ord_omega.mem_trans h h') id, Or.inr⟩
        change omega V ∈ succ (bin β (omega V)); rw [this]; exact self_mem_succ _
      · have : bin (omega V) (omega V) = omega V := ext fun z => by rw [mem_bin, or_self]
        change omega V ∈ succ (bin (omega V) (omega V)); rw [this]; exact self_mem_succ _
      · have : bin β (omega V) = β := ext fun z => by
          rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h' => hβ_ord.mem_trans h h'), Or.inl⟩
        change omega V ∈ succ (bin β (omega V)); rw [this]; exact mem_succ.mpr (.inl h)
    exact mem_asymm hαω hω_in_α
  have hα_code : α ∈ codeSubset n κ := by
    unfold codeSubset
    rw [mem_bin, mem_repl (by unfold embedBase double doubleFn; definable)]
    right
    refine ⟨α, hακ, ?_⟩
    unfold embedBase; rw [ifSet_neg hα_not_ω]
  have hα_in_β : α ∈ β := ord_of_mem_vRank hβ_ord (cκ.ord.mem hακ) (hsub α hα_code)
  have hβ_in_α : β ∈ α := by
    rcases hβ_ord.trichotomy ord_omega with h | rfl | h
    · have : bin β (omega V) = omega V := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h' => ord_omega.mem_trans h h') id, Or.inr⟩
      change β ∈ succ (bin β (omega V)); rw [this]; exact mem_succ.mpr (.inl h)
    · have : bin (omega V) (omega V) = omega V := ext fun z => by rw [mem_bin, or_self]
      change omega V ∈ succ (bin (omega V) (omega V)); rw [this]; exact self_mem_succ _
    · have : bin β (omega V) = β := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h' => hβ_ord.mem_trans h h'), Or.inl⟩
      change β ∈ succ (bin β (omega V)); rw [this]; exact self_mem_succ _
  have _ := hn
  exact mem_asymm hα_in_β hβ_in_α

/-- Parameter-free formula defining `vRank κ` inside `cumOmega F (oneExtSingBase κ p)`:
the unique maximum transitive set whose elements all satisfy `phiSingF`. -/
def isMaxPhiTransF {α : Type} (T : α) : Formula α :=
  (transSatF T).and
    ((Formula.all ((Formula.mem none (some T)).imp (phiSingF none))).and
      (Formula.all (((transSatF none).and
        (Formula.all ((Formula.mem none (some none)).imp (phiSingF none)))).imp
          (subSatF none (some T)))))

/-- **HEADLINE THEOREM 1E (Sharp Rank-`κ + ω` Refutation Above `V_{κ+1}` for BOTH `L_ω(A')` and `V_ω(A')`):**
At EVERY 1-extendible cardinal `κ` (`p : V_{κ+1} ≺ V_{H+1}`, `crit(p) = κ`), the minimal transitive
singleton-tower extension `A' = V_{κ+1} ∪ {singIter S* n : n ∈ ω}` (strictly inside `V_{κ + ω}`)
admits NO non-trivial `Elementary (cumOmega F A') q` with `crit(q) < κ` — simultaneously refuting
both `L_ω(A')` and `V_ω(A')` without any `hull` scaffolding or `q(κ) = κ` assumption! -/
theorem no_1extendible_cumOmega_above_Vkp1 {F : V → V} (hF : CumOmegaStep F)
    (hgdef : ∀ X, gDef X ⊆ F X)
    {κ H p : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ∃ q c, Elementary (cumOmega F (oneExtSingBase κ p)) q ∧ CriticalAt q c ∧ c ∈ κ := by
  rintro ⟨q, c, eq, cqc, hcκ⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, _, _, hs_each, _⟩ := oneExt_props oκ oH ep cp
  let s := oneExtSeries κ p
  let Sstar := oneExtCodeSet κ p
  let A' := oneExtSingBase κ p
  let M := cumOmega F A'
  have dSstar : D₁ (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app s n ∧ X = codeSubset n A) := by
    unfold s oneExtSeries oneExtSeed oneExtStep codeSubset embedBase double doubleFn odd; definable
  have hSstar_sub_pow : Sstar ⊆ pow κ := fun _ h => ((mem_sep dSstar).mp h).1
  have hSstar_sub_Vkp1 : Sstar ⊆ vRank (succ κ) := fun X hX =>
    (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ ((mem_pow.mp (hSstar_sub_pow X hX)) z hz)
  have h0_in_Sstar : codeSubset ∅ κ ∈ Sstar := (mem_sep dSstar).mpr
    ⟨mem_pow.mpr (codeSubset_sub cκ empty_mem_omega (fun _ h => h)),
     ∅, empty_mem_omega, κ, top_mem_of_KW (hs_each ∅ empty_mem_omega), rfl⟩
  have h1_in_Sstar : codeSubset (succ ∅) κ ∈ Sstar := (mem_sep dSstar).mpr
    ⟨mem_pow.mpr (codeSubset_sub cκ (succ_mem_omega empty_mem_omega) (fun _ h => h)),
     succ ∅, succ_mem_omega empty_mem_omega, κ, top_mem_of_KW (hs_each _ (succ_mem_omega empty_mem_omega)), rfl⟩
  have h0_not_Vk : codeSubset ∅ κ ∉ vRank κ := codeSubset_top_not_mem_vRank cκ empty_mem_omega
  have hSstar_not_sing : ∀ y, Sstar ≠ up y y := by
    intro y heq
    have h0y : codeSubset ∅ κ = y := by
      rcases mem_up.mp (heq ▸ h0_in_Sstar) with h | h <;> exact h
    have h1y : codeSubset (succ ∅) κ = y := by
      rcases mem_up.mp (heq ▸ h1_in_Sstar) with h | h <;> exact h
    have h01 := (codeSubset_inj empty_mem_omega (succ_mem_omega empty_mem_omega) (h0y.trans h1y.symm)).1
    have h0s : (∅ : V) ∈ succ ∅ := self_mem_succ ∅
    rw [← h01] at h0s
    exact not_mem_empty ∅ h0s
  have hSstar_not_Vkp1 : Sstar ∉ vRank (succ κ) := by
    intro hmem
    exact h0_not_Vk ((mem_vRank_succ_iff oκ).mp hmem _ h0_in_Sstar)
  have hTail_not_Vk : ∀ n, n ∈ omega V → app (singIter Sstar) n ∉ vRank κ := by
    refine omega_induction (fun n => app (singIter Sstar) n ∉ vRank κ)
      (by unfold singIter; definable) ?_ ?_
    · rw [singIter_zero]
      intro hmem; exact h0_not_Vk (trans_vRank oκ _ hmem _ h0_in_Sstar)
    · intro k hk ih hmem
      rw [singIter_succ hk] at hmem
      exact ih (trans_vRank oκ _ hmem _ (mem_up.mpr (.inl rfl)))
  have hTail_not_Vkp1 : ∀ n, n ∈ omega V → app (singIter Sstar) n ∉ vRank (succ κ) := by
    intro n hn hmem
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [singIter_zero] at hmem; exact hSstar_not_Vkp1 hmem
    · rw [singIter_succ hk] at hmem
      exact hTail_not_Vk k hk ((mem_vRank_succ_iff oκ).mp hmem _ (mem_up.mpr (.inl rfl)))
  -- 1. `A'` is transitive.
  have hA' : TransSet A' := by
    intro x hx y hy
    rcases mem_bin.mp hx with hxV | hxT
    · exact mem_bin.mpr (.inl (trans_vRank oκ.succ x hxV y hy))
    · obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hxT
      rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
      · rw [singIter_zero] at hy
        exact mem_bin.mpr (.inl (hSstar_sub_Vkp1 y hy))
      · rw [singIter_succ hk] at hy
        rcases mem_up.mp hy with rfl | rfl <;> exact mem_bin.mpr (.inr (mem_singChain_iff.mpr ⟨k, hk, rfl⟩))
  have hM : TransSet M := cumOmega_trans hF hA'
  have hVk_A' : vRank κ ∈ A' := mem_bin.mpr (.inl (vRank_mem_vRank_succ oκ))
  have hVk_M : vRank κ ∈ M := sub_cumOmega hF A' _ hVk_A'
  have hκ_A' : κ ∈ A' := mem_bin.mpr (.inl (ord_mem_vRank oκ.succ (self_mem_succ κ)))
  have hκ_M : κ ∈ M := sub_cumOmega hF A' _ hκ_A'
  have hSstar_A' : Sstar ∈ A' := mem_bin.mpr (.inr (mem_singChain_iff.mpr ⟨∅, empty_mem_omega, (singIter_zero _).symm⟩))
  have hSstar_M : Sstar ∈ M := sub_cumOmega hF A' _ hSstar_A'
  -- 2. `singChain Sstar ∈ gDef A' ⊆ M`.
  have hTail_M : singChain Sstar ∈ M := by
    let ψ : Formula (Option (Fin 1)) :=
      exSat ((Formula.mem none (some none)).and (.neg (Formula.mem none (some (some ⟨0, by omega⟩)))))
    have hsep_eq : singChain Sstar = sep A' (fun z => ψ.sat A' (extendEnv (fun _ : Fin 1 => vRank κ) z)) := by
      apply ext; intro z
      rw [mem_sep (by
        have h1 : ∀ z, ψ.sat A' (extendEnv (fun _ : Fin 1 => vRank κ) z) ↔
            ∃ w, w ∈ A' ∧ w ∈ z ∧ w ∉ vRank κ := fun z => by
          simp only [ψ, Formula.sat_ex, Formula.sat, extendEnv]
        have heq : (fun z => ψ.sat A' (extendEnv (fun _ : Fin 1 => vRank κ) z)) =
            (fun z => ∃ w, w ∈ A' ∧ w ∈ z ∧ w ∉ vRank κ) := funext fun z => propext (h1 z)
        rw [heq]; intro Γ u du; definable)]
      simp only [ψ, Formula.sat_ex, Formula.sat, extendEnv]
      constructor
      · intro hzT
        obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hzT
        refine ⟨mem_bin.mpr (.inr hzT), ?_⟩
        rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
        · rw [singIter_zero]
          exact ⟨codeSubset ∅ κ, mem_bin.mpr (.inl (hSstar_sub_Vkp1 _ h0_in_Sstar)), h0_in_Sstar, h0_not_Vk⟩
        · rw [singIter_succ hk]
          exact ⟨app (singIter Sstar) k, mem_bin.mpr (.inr (mem_singChain_iff.mpr ⟨k, hk, rfl⟩)),
            mem_up.mpr (.inl rfl), hTail_not_Vk k hk⟩
      · rintro ⟨hzA', w, _, hwz, hwnot⟩
        rcases mem_bin.mp hzA' with hzV | hzT
        · exact (hwnot ((mem_vRank_succ_iff oκ).mp hzV w hwz)).elim
        · exact hzT
    have hdef : singChain Sstar ∈ gDef A' :=
      hsep_eq ▸ gDef_meta_formula_sep A' ψ (fun _ => vRank κ) (fun _ => hVk_A')
    exact step1_sub_cumOmega hF A' _ (hgdef A' _ hdef)
  -- 3. Characterize `phiSingF` inside `M`: `phiSingF x ↔ x ∈ vRank κ ∨ x ∈ singChain Sstar`.
  have hPhi_Vk : ∀ x, x ∈ vRank κ → (phiSingF ()).sat M (fun _ : Unit => x) := by
    intro x hx
    obtain ⟨β, hβκ, hxβ⟩ := (mem_vRank_iff oκ).mp hx
    let addβ := omegaRec (succ β) succ
    have hadd_in : ∀ n, n ∈ omega V → app addβ n ∈ κ :=
      omegaRec_closed (f := succ) (by definable) (cκ.limit β hβκ) (fun y hy => cκ.limit y hy)
    have hiter_in : ∀ n, n ∈ omega V → app (singIter x) n ∈ vRank (app addβ n) := by
      refine omega_induction (fun n => app (singIter x) n ∈ vRank (app addβ n))
        (by unfold singIter addβ; definable) ?_ ?_
      · rw [singIter_zero, omegaRec_zero (f := succ) (by definable)]
        exact (mem_vRank_succ_iff (oκ.mem hβκ)).mpr hxβ
      · intro k hk ih
        rw [singIter_succ hk, omegaRec_succ (f := succ) (by definable) hk]
        exact (mem_vRank_succ_iff (oκ.mem (hadd_in k hk))).mpr fun z hz => by
          rcases mem_up.mp hz with rfl | rfl <;> exact ih
    have htx_M : singChain x ∈ M := sub_cumOmega hF A' _ (mem_bin.mpr (.inl
      ((mem_vRank_succ_iff oκ).mpr fun z hz => by
        obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hz
        exact vRank_mono_mem oκ (hadd_in n hn) _ (hiter_in n hn))))
    rw [phiSingF_spec hM]
    refine ⟨singChain x, htx_M, mem_singChain_iff.mpr ⟨∅, empty_mem_omega, (singIter_zero x).symm⟩, ?_⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hy
    exact mem_singChain_iff.mpr ⟨succ n, succ_mem_omega hn, (singIter_succ hn).symm⟩
  have hPhi_tail : ∀ x, x ∈ singChain Sstar → (phiSingF ()).sat M (fun _ : Unit => x) := by
    intro x hxT
    rw [phiSingF_spec hM]
    refine ⟨singChain Sstar, hTail_M, hxT, ?_⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hy
    exact mem_singChain_iff.mpr ⟨succ n, succ_mem_omega hn, (singIter_succ hn).symm⟩
  have hPhi_iff : ∀ x, x ∈ M →
      ((phiSingF ()).sat M (fun _ : Unit => x) ↔ x ∈ vRank κ ∨ x ∈ singChain Sstar) := by
    intro x _
    constructor
    · intro hpx
      obtain ⟨S, hSM, hxS, hclS⟩ := (phiSingF_spec hM).mp hpx
      have hxA' : x ∈ A' := birth_level_singleton hF hA' hSM hxS hclS
      have huxA' : up x x ∈ A' := birth_level_singleton hF hA' hSM (hclS x hxS) hclS
      rcases mem_bin.mp hxA' with hxVkp1 | hxT
      · by_cases hxVk : x ∈ vRank κ
        · exact .inl hxVk
        · exfalso
          rcases mem_bin.mp huxA' with huxV | huxT
          · exact hxVk ((mem_vRank_succ_iff oκ).mp huxV x (mem_up.mpr (.inl rfl)))
          · obtain ⟨n, hn, heq⟩ := mem_singChain_iff.mp huxT
            rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
            · rw [singIter_zero] at heq; exact hSstar_not_sing x heq.symm
            · rw [singIter_succ hk] at heq
              have hxk : x = app (singIter Sstar) k := up_singleton_inj heq
              exact hTail_not_Vkp1 k hk (hxk ▸ hxVkp1)
      · exact .inr hxT
    · rintro (hxVk | hxT)
      · exact hPhi_Vk x hxVk
      · exact hPhi_tail x hxT
  -- 4. Pin `vRank κ` parameter-free via `isMaxPhiTransF`!
  have hV_spec : ∀ T, T ∈ M →
      ((isMaxPhiTransF ()).sat M (fun _ : Unit => T) ↔ T = vRank κ) := by
    intro T hTM
    have hsub_of : ∀ T', T' ∈ M → TransSet T' →
        (∀ y, y ∈ T' → (phiSingF ()).sat M (fun _ : Unit => y)) → T' ⊆ vRank κ := by
      intro T' hT'M htr' hall' y hy
      rcases (hPhi_iff y (hM _ hT'M y hy)).mp (hall' y hy) with hyV | hyT
      · exact hyV
      · exfalso
        obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hyT
        have hS_in_T' : Sstar ∈ T' := by
          have hdown : ∀ m, m ∈ omega V → app (singIter Sstar) m ∈ T' → Sstar ∈ T' := by
            refine omega_induction (fun m => app (singIter Sstar) m ∈ T' → Sstar ∈ T')
              (by unfold singIter; definable) ?_ ?_
            · rw [singIter_zero]; exact id
            · intro k hk ih hsk
              rw [singIter_succ hk] at hsk
              exact ih (htr' _ hsk _ (mem_up.mpr (.inl rfl)))
          exact hdown n hn hy
        have h0_in_T' : codeSubset ∅ κ ∈ T' := htr' _ hS_in_T' _ h0_in_Sstar
        rcases (hPhi_iff _ (hM _ hT'M _ h0_in_T')).mp (hall' _ h0_in_T') with h0V | h0T
        · exact h0_not_Vk h0V
        · obtain ⟨m, hm, heq⟩ := mem_singChain_iff.mp h0T
          exact hTail_not_Vkp1 m hm (heq ▸ hSstar_sub_Vkp1 _ h0_in_Sstar)
    have hsat_iff : (isMaxPhiTransF ()).sat M (fun _ : Unit => T) ↔
        TransSet T ∧ (∀ y, y ∈ T → (phiSingF ()).sat M (fun _ : Unit => y)) ∧
          ∀ T', T' ∈ M → TransSet T' →
            (∀ y, y ∈ T' → (phiSingF ()).sat M (fun _ : Unit => y)) → T' ⊆ T := by
      simp only [isMaxPhiTransF, Formula.sat, Formula.sat_imp, extendEnv]
      have hphi_env : ∀ {α : Type} (e : α → V) (y : V),
          ((phiSingF none).sat M (extendEnv e y) ↔ (phiSingF ()).sat M (fun _ : Unit => y)) := fun e y => by
        rw [phiSingF_spec hM (x := none) (v := extendEnv e y),
            phiSingF_spec hM (x := ()) (v := fun _ : Unit => y)]
        simp only [extendEnv]
      constructor
      · rintro ⟨htT, hallT, hmax⟩
        refine ⟨(transSatF_spec hM hTM).mp htT, fun y hy => (hphi_env _ y).mp (hallT y (hM _ hTM y hy) hy),
          fun T' hT'M htr' hall' => ?_⟩
        have hsubM := hmax T' hT'M ⟨(transSatF_spec hM hT'M).mpr htr',
          fun y _ hy => (hphi_env _ y).mpr (hall' y hy)⟩
        exact (subSatF_spec hM (x := none) (y := some ()) (v := extendEnv (fun _ : Unit => T) T') hT'M).mp hsubM
      · rintro ⟨htrT, hallT, hmax⟩
        refine ⟨(transSatF_spec hM hTM).mpr htrT, fun y _ hy => (hphi_env _ y).mpr (hallT y hy),
          fun T' hT'M ⟨htT', hallT'⟩ => ?_⟩
        have hsub := hmax T' hT'M ((transSatF_spec hM hT'M).mp htT')
          (fun y hy => (hphi_env _ y).mp (hallT' y (hM _ hT'M y hy) hy))
        exact (subSatF_spec hM (x := none) (y := some ()) (v := extendEnv (fun _ : Unit => T) T') hT'M).mpr hsub
    rw [hsat_iff]
    constructor
    · rintro ⟨htrT, hallT, hmax⟩
      have h1 : T ⊆ vRank κ := hsub_of T hTM htrT hallT
      have h2 : vRank κ ⊆ T := hmax (vRank κ) hVk_M (trans_vRank oκ) hPhi_Vk
      exact ext fun z => ⟨h1 z, h2 z⟩
    · rintro rfl
      exact ⟨trans_vRank oκ, hPhi_Vk, hsub_of⟩
  have hqVk : app q (vRank κ) = vRank κ :=
    (hV_spec _ (eq.1.app hVk_M)).mp ((eq.2 (isMaxPhiTransF ()) (fun _ => vRank κ) (fun _ => hVk_M)).mp
      ((hV_spec _ hVk_M).mpr rfl))
  -- 5. Pin `κ` from `vRank κ` as the unique ordinal `= Ord ∩ vRank κ`!
  let ordCapF : Formula Bool :=
    (ordSatF false).and (Formula.all ((ordSatF none).imp
      ((Formula.mem none (some false)).equiv (Formula.mem none (some true)))))
  have hordCap : ∀ x, x ∈ M → (ordCapF.sat M (env2 (vRank κ) x) ↔ x = κ) := by
    intro x hxM
    simp only [ordCapF, Formula.sat, Formula.sat_imp, Formula.sat_equiv, extendEnv, env2]
    constructor
    · rintro ⟨hox, hiff⟩
      have ox : Ord x := (ordSatF_spec hM hxM).mp hox
      apply ext; intro z
      constructor
      · intro hzx
        have oz := ox.mem hzx
        have hzM := hM _ hxM z hzx
        exact ord_of_mem_vRank oκ oz ((hiff z hzM ((ordSatF_spec hM hzM).mpr oz)).mp hzx)
      · intro hzκ
        have oz := oκ.mem hzκ
        have hzV := ord_mem_vRank oκ hzκ
        have hzM := hM _ hVk_M z hzV
        exact (hiff z hzM ((ordSatF_spec hM hzM).mpr oz)).mpr hzV
    · rintro rfl
      refine ⟨(ordSatF_spec hM hκ_M).mpr oκ, fun z hzM hoz => ?_⟩
      have oz := (ordSatF_spec hM hzM).mp hoz
      exact ⟨fun hz => ord_mem_vRank oκ hz, fun hz => ord_of_mem_vRank oκ oz hz⟩
  have hqκ : app q κ = κ := by
    have hsat := (eq.2 ordCapF (env2 (vRank κ) κ) (env2_in hVk_M hκ_M)).mp ((hordCap κ hκ_M).mpr rfl)
    have hfun : (fun b => app q (env2 (vRank κ) κ b)) = env2 (vRank κ) (app q κ) := by
      funext b; cases b <;> simp [env2, hqVk]
    rw [hfun] at hsat
    exact (hordCap _ (eq.1.app hκ_M)).mp hsat
  -- 6. Pin `Sstar` from `vRank κ` as the unique `x` with `rootSingF x ∧ x ∉ vRank κ`!
  let pinSstarF : Formula Bool := (rootSingF false).and (.neg (Formula.mem false true))
  have hpinS : ∀ x, x ∈ M → (pinSstarF.sat M (env2 (vRank κ) x) ↔ x = Sstar) := by
    intro x hxM
    simp only [pinSstarF, Formula.sat, env2]
    rw [rootSingF_spec hM (x := false) (v := env2 (vRank κ) x) hxM]
    simp only [env2]
    constructor
    · rintro ⟨⟨hpx, hnot⟩, hxnotV⟩
      have hpx' : (phiSingF ()).sat M (fun _ : Unit => x) := (phiSingF_spec hM).mpr hpx
      have hxT : x ∈ singChain Sstar := ((hPhi_iff x hxM).mp hpx').resolve_left hxnotV
      obtain ⟨n, hn, rfl⟩ := mem_singChain_iff.mp hxT
      rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
      · exact singIter_zero Sstar
      · exfalso
        have hkT : app (singIter Sstar) k ∈ singChain Sstar := mem_singChain_iff.mpr ⟨k, hk, rfl⟩
        exact hnot ⟨app (singIter Sstar) k, sub_cumOmega hF A' _ (mem_bin.mpr (.inr hkT)),
          (phiSingF_spec hM).mp (hPhi_tail _ hkT), singIter_succ hk⟩
    · rintro rfl
      refine ⟨⟨(phiSingF_spec hM).mp (hPhi_tail Sstar (mem_singChain_iff.mpr ⟨∅, empty_mem_omega, (singIter_zero _).symm⟩)), ?_⟩,
        fun h => h0_not_Vk (trans_vRank oκ _ h _ h0_in_Sstar)⟩
      rintro ⟨y, _, _, heq⟩
      exact hSstar_not_sing y heq
  have hqSstar : app q Sstar = Sstar := by
    have hsat := (eq.2 pinSstarF (env2 (vRank κ) Sstar) (env2_in hVk_M hSstar_M)).mp ((hpinS Sstar hSstar_M).mpr rfl)
    have hfun : (fun b => app q (env2 (vRank κ) Sstar b)) = env2 (vRank κ) (app q Sstar) := by
      funext b; cases b <;> simp [env2, hqVk]
    rw [hfun] at hsat
    exact (hpinS _ (eq.1.app hSstar_M)).mp hsat
  -- 7. Restrict `q` to `q0 : vRank κ ≺ vRank κ` and derive `Pass κ s q0`, contradicting `oneExtendible_empty_pass_obstruction`!
  let q0 := graph (vRank κ) (app q)
  have hq0_app : ∀ x, x ∈ vRank κ → app q0 x = app q x := fun _ hx => app_graph (by definable) hx
  have eq0 : Elementary (vRank κ) q0 := eq.restrict_fixed_elem hM hVk_M hqVk
  have cqc0 : CriticalAt q0 c := ⟨cqc.1, by rw [hq0_app c (ord_mem_vRank oκ hcκ)]; exact cqc.2.1,
    fun x hx => by rw [hq0_app x (ord_mem_vRank oκ (oκ.mem_trans hcκ hx))]; exact cqc.2.2 x hx⟩
  have hqA_eq : ∀ A, A ∈ pow κ → app q A = liftFun κ q0 A := by
    intro A hAp
    have hA : A ⊆ κ := mem_pow.mp hAp
    have hAM : A ∈ M := sub_cumOmega hF A' _ (mem_bin.mpr (.inl
      ((mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx))))
    have hqA_sub : app q A ⊆ κ := by
      have h1 := (eq.toElemEmb.sub_iff hM hM hAM hκ_M).mp hA
      rwa [hqκ] at h1
    have hqcap : ∀ ξ, ξ ∈ κ → app q (cap A ξ) = cap (app q A) (app q ξ) := fun ξ hξ => by
      have hξM : ξ ∈ M := hM _ hκ_M ξ hξ
      have hCM : cap A ξ ∈ M := sub_cumOmega hF A' _ (mem_bin.mpr (.inl
        ((mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hA z (mem_cap.mp hz).1))))
      let capF : Formula (Fin 3) :=
        Formula.all ((Formula.mem none (some ⟨2, by omega⟩)).equiv
          ((Formula.mem none (some ⟨0, by omega⟩)).and (Formula.mem none (some ⟨1, by omega⟩))))
      let v3 : Fin 3 → V := fun k => match k with | ⟨0, _⟩ => A | ⟨1, _⟩ => ξ | ⟨2, _⟩ => cap A ξ
      have hv3 : ∀ k, v3 k ∈ M := fun k => match k with
        | ⟨0, _⟩ => hAM | ⟨1, _⟩ => hξM | ⟨2, _⟩ => hCM
      have hsat : capF.sat M v3 := by
        simp only [capF, Formula.sat, Formula.sat_equiv, extendEnv, v3]
        intro z _; exact mem_cap
      have hqsat := (eq.2 capF v3 hv3).mp hsat
      simp only [capF, Formula.sat, Formula.sat_equiv, extendEnv, v3] at hqsat
      apply ext; intro z; rw [mem_cap]
      by_cases hzM : z ∈ M
      · exact hqsat z hzM
      · exact ⟨fun h => (hzM (hM _ (eq.1.app hCM) z h)).elim,
               fun ⟨h, _⟩ => (hzM (hM _ (eq.1.app hAM) z h)).elim⟩
    apply ext; intro z
    rw [mem_liftFun]
    constructor
    · intro hz
      have hzκ : z ∈ κ := hqA_sub z hz
      have hsz : succ z ∈ κ := cκ.limit z hzκ
      have hz_lt : z ∈ app q (succ z) := by
        rcases (eq0.vRank_props cκ).1 (succ z) hsz |>.2 with h | h
        · rw [← hq0_app _ (ord_mem_vRank oκ hsz), ← h]; exact self_mem_succ z
        · rw [hq0_app _ (ord_mem_vRank oκ hsz)] at h
          exact (oκ.mem (hq0_app _ (ord_mem_vRank oκ hsz) ▸ (eq0.vRank_props cκ).1 (succ z) hsz |>.1)).mem_trans
            h (self_mem_succ z)
      refine ⟨succ z, hsz, ?_⟩
      have hcapV : cap A (succ z) ∈ vRank κ :=
        (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank oκ hsz) (fun _ h => (mem_cap.mp h).2)
      rw [hq0_app _ hcapV, hqcap (succ z) hsz, mem_cap]
      exact ⟨hz, hz_lt⟩
    · rintro ⟨ξ, hξ, hz⟩
      have hcapV : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank oκ hξ) (fun _ h => (mem_cap.mp h).2)
      rw [hq0_app _ hcapV, hqcap ξ hξ, mem_cap] at hz
      exact hz.1
  have hq0_pass : Pass κ s q0 := by
    intro n hn
    apply Pass_of_lift_preserves cκ eq0 (hs_each n hn)
    intro A hAp
    have hA : A ⊆ κ := mem_pow.mp hAp
    have hcAp : codeSubset n A ∈ pow κ := mem_pow.mpr (codeSubset_sub cκ hn hA)
    have hiff1 : A ∈ app s n ↔ codeSubset n A ∈ Sstar := by
      dsimp only [Sstar, oneExtCodeSet]
      rw [mem_sep dSstar]
      exact ⟨fun hAn => ⟨hcAp, n, hn, A, hAn, rfl⟩,
        fun ⟨_, m, hm, B, hBm, heq⟩ => by obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq; exact hBm⟩
    have hiff2 : liftFun κ q0 A ∈ app s n ↔ codeSubset n (liftFun κ q0 A) ∈ Sstar := by
      dsimp only [Sstar, oneExtCodeSet]
      rw [mem_sep dSstar]
      exact ⟨fun hAn => ⟨mem_pow.mpr (codeSubset_sub cκ hn (liftFun_sub cκ eq0 hA)), n, hn, liftFun κ q0 A, hAn, rfl⟩,
        fun ⟨_, m, hm, B, hBm, heq⟩ => by obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq; exact hBm⟩
    have hcAM : codeSubset n A ∈ M := sub_cumOmega hF A' _ (mem_bin.mpr (.inl
      ((mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ ((mem_pow.mp hcAp) x hx))))
    have h3 : codeSubset n A ∈ Sstar ↔ liftFun κ q0 (codeSubset n A) ∈ Sstar := by
      have h := (eq.fragment hM).preserves hcAM hSstar_M
      rwa [hqSstar, hqA_eq _ hcAp] at h
    rw [liftFun_codeSubset cκ eq0 hn hA] at h3
    exact hiff1.trans (h3.trans hiff2.symm)
  exact oneExtendible_empty_pass_obstruction oκ oH ep cp ⟨q0, c, eq0, cqc0, hcκ, hq0_pass⟩

/-- Corollary 1E-L: `L_ω(V_{κ+1} ∪ {singIter S* n : n ∈ ω})` admits NO `q ≺` with `crit(q) < κ`. -/
theorem no_1extendible_lOmega_above_Vkp1 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ∃ q c, Elementary (lOmega (oneExtSingBase κ p)) q ∧ CriticalAt q c ∧ c ∈ κ :=
  no_1extendible_cumOmega_above_Vkp1 cumOmegaStep_gDef (fun _ _ h => h) oκ oH ep cp

/-- Corollary 1E-V: `V_ω(V_{κ+1} ∪ {singIter S* n : n ∈ ω})` admits NO `q ≺` with `crit(q) < κ`. -/
theorem no_1extendible_vOmega_above_Vkp1 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ∃ q c, Elementary (vOmega (oneExtSingBase κ p)) q ∧ CriticalAt q c ∧ c ∈ κ :=
  no_1extendible_cumOmega_above_Vkp1 cumOmegaStep_pow (fun X => gDef_sub_pow X) oκ oH ep cp

/-! ## Section 5: Countable-Ordinal-Sequence Cliff (ZERO `UA_wf`), Orbit Intersection & Aperiodicity, and Finite-Union Barrier -/

/-- **HEADLINE THEOREM 2C (Pure-`ZF` Seed-Fixing Refutation — ZERO `UA_wf`, ZERO `P²(κ)`):**
For EVERY 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}` (`crit(p) = κ`), NO `Elementary (vRank H) q`
moving an ordinal below `κ` can fix every ordinal `app (oneExtSeed κ p) n` (`n ∈ omega V`)! -/
theorem oneExtendible_no_seed_fixing_gen {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    {q x₀ : V} (eq : Elementary (vRank H) q) (hx₀ : x₀ ∈ κ) (hmove : app q x₀ ≠ x₀) :
    ¬ ∀ n, n ∈ omega V → app q (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n := by
  intro hfix
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨hb0, _, _, hb_step, hs_each, _⟩ := oneExt_props oκ oH ep cp
  have hqκ : app q κ = κ := by
    have h0 := hfix ∅ empty_mem_omega
    rwa [hb0] at h0
  have hqGood : SmallRowGood H (smallRecord H) q := eq.smallRowGood cH
  obtain ⟨hqTests, _⟩ := hqGood.2.2 cH κ hκH hqκ
  obtain ⟨hqD, _⟩ := hqTests cκ.thin
  let q0 := graph (vRank κ) (app q)
  have hq0_app : ∀ x, x ∈ vRank κ → app q0 x = app q x := fun _ hx => app_graph (by definable) hx
  have eq0 : Elementary (vRank κ) q0 := eq.restrict_vRank cH hκH hqκ
  have hmv_eq : movedSet q0 κ = movedSet q κ := by
    apply ext; intro z
    rw [mem_movedSet, mem_movedSet]
    exact ⟨fun ⟨hzκ, hlt⟩ => ⟨hzκ, hq0_app z (ord_mem_vRank oκ hzκ) ▸ hlt⟩,
           fun ⟨hzκ, hlt⟩ => ⟨hzκ, (hq0_app z (ord_mem_vRank oκ hzκ)).symm ▸ hlt⟩⟩
  have hq0_pass : Pass κ (oneExtSeries κ p) q0 := by
    intro n hn
    rw [hmv_eq]
    obtain ⟨hml, hqDkw, hkrEq⟩ := hqD (app (oneExtSeries κ p) n) (hs_each n hn)
    have hrk_fix : app (kRank κ κ) (app q (app (oneExtSeries κ p) n)) =
        app (kRank κ κ) (app (oneExtSeries κ p) n) := by
      rw [← hkrEq, ← hb_step n hn]
      exact hfix (succ n) (succ_mem_omega hn)
    have hqsn : app q (app (oneExtSeries κ p) n) = app (oneExtSeries κ p) n :=
      fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml (hs_each n hn) hqDkw hrk_fix
    intro hmem
    have hmem' : movedSet q κ ∈ app q (app (oneExtSeries κ p) n) := hqsn.symm ▸ hmem
    have hkrel := movedSet_KRel oκ hml (hs_each n hn) hqDkw hmem'
    rw [hqsn] at hkrel
    exact mem_not_self _ (kRank_lt (cκ.thin.kwf oκ) (hs_each n hn) (hs_each n hn) hkrel)
  have hq0_move : app q0 x₀ ≠ x₀ := by
    rw [hq0_app x₀ (ord_mem_vRank oκ hx₀)]; exact hmove
  exact oneExtendible_empty_pass_obstruction_gen oκ oH ep cp eq0 hx₀ hq0_move hq0_pass

/-- Critical-point form of `oneExtendible_no_seed_fixing`. -/
theorem oneExtendible_no_seed_fixing {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ∃ q c, Elementary (vRank H) q ∧ CriticalAt q c ∧ c ∈ κ ∧
      ∀ n, n ∈ omega V → app q (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n := by
  rintro ⟨q, c, eq, cqc, hcκ, hfix⟩
  exact oneExtendible_no_seed_fixing_gen oκ oH ep cp eq hcκ cqc.2.1 hfix

/-- Countable-ordinal-sequence fixing at `κ`: for every closed rank `H > κ` and every
ordinal sequence `b : ω → H`, some `q : V_H ≺ V_H` with `crit(q) < κ` fixes every `b(n)`. -/
def OrdSeqFixing (κ : V) : Prop :=
  ∀ H b, ClosedRank H → κ ∈ H → IsFun b (omega V) H →
    ∃ q c, Elementary (vRank H) q ∧ CriticalAt q c ∧ c ∈ κ ∧
      ∀ n, n ∈ omega V → app q (app b n) = app b n

/-- **HEADLINE THEOREM 2C' (Refutation of `OneExtendible κ ∧ OrdSeqFixing κ` in Pure `ZF` — ZERO `UA_wf`):**
Fixing countable ordinal sequences below `H` (as opposed to finite tuples, which `rBC`/`TR`/`SR`/`ZFR` fix)
is refuted in pure `ZF` at every 1-extendible cardinal `κ`! -/
theorem no_1extendible_OrdSeqFixing (κ : V) : ¬ (OneExtendible κ ∧ OrdSeqFixing κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, hfix⟩
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, hb_in, _, _, _, _⟩ := oneExt_props oκ oH ep cp
  let b := graph (omega V) (app (oneExtSeed κ p))
  have db : T₁ (app (oneExtSeed κ p)) := by unfold oneExtSeed oneExtStep; definable
  have hb_fun : IsFun b (omega V) H := isFun_graph db hb_in
  obtain ⟨q, c, eq, cqc, hcκ, hqb⟩ := hfix H b cH hκH hb_fun
  refine oneExtendible_no_seed_fixing oκ oH ep cp ⟨q, c, eq, cqc, hcκ, fun n hn => ?_⟩
  have h1 := hqb n hn
  rwa [app_graph db hn] at h1

/-- **HEADLINE THEOREM 2D (Lexicographic-Minimization Obstruction for `DC` / `OD` Series Selection):**
No 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}` can realize a Ketonen-rank sequence `r : ω → H`
that is fixed (together with `κ`) by any `Elementary (vRank H) q` with `crit(q) < κ`!
In particular, any decreasing `ω`-chain `S_0 ⊇ S_1 ⊇ ⋯` lexicographically minimizing
`kRank_κ(s_p(n))` over 1-extendible witnesses at `(κ, H)` MUST have empty intersection `⋂_n S_n = ∅`
whenever an `OD({κ, H})`-fixing `q : V_H ≺ V_H` (`crit(q) < κ, q(κ) = κ`) exists! -/
theorem no_lex_min_oneExtSeries {κ H p r q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hreal : ∀ n, n ∈ omega V → app (kRank κ κ) (app (oneExtSeries κ p) n) = app r n)
    (eq : Elementary (vRank H) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hqκ : app q κ = κ)
    (hqr : ∀ n, n ∈ omega V → app q (app r n) = app r n) : False := by
  obtain ⟨hb0, _, _, hb_step, _, _⟩ := oneExt_props oκ oH ep cp
  refine oneExtendible_no_seed_fixing oκ oH ep cp ⟨q, c, eq, cqc, hcκ, fun n hn => ?_⟩
  rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
  · rw [hb0]; exact hqκ
  · rw [hb_step k hk, hreal k hk]; exact hqr k hk

/-- **HEADLINE THEOREM 2E (Pure-`ZF` `TwoMaps` Countable-Ordinal-Sequence Cliff — ZERO `OneExtendible`, ZERO `UA_wf`):**
For EVERY `TwoMaps` fork `(h, d, e)` at `δ`, EVERY `TwinSeries h d e b s`, and EVERY `θ > h`
bounding `kRank_h(s(n))`, NO `q` with `Action θ q` and `LowerMap (succ h) (localRecord (succ h)) q`
fixing `h` and moving an ordinal below `δ` can fix every `app (kRank h h) (app s n)` (`n ∈ omega V`)! -/
theorem twoMaps_no_rank_seq_fixing {δ h d e b s θ q x : V}
    (od : Ord δ) (oh : Ord h) (th : Thin h) (dh : δ ∈ h)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (agree : ∀ z, z ∈ δ → app d z = app e z)
    (w : TwinSeries h d e b s)
    (oθ : Ord θ) (hhθ : h ∈ θ)
    (hbnd : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ θ)
    (act : Action θ q)
    (m : LowerMap (succ h) (localRecord (succ h)) q)
    (eqh : app q h = h) (hx : x ∈ δ) (hmove : app q x ≠ x) :
    ¬ ∀ n, n ∈ omega V → app q (app (kRank h h) (app s n)) = app (kRank h h) (app s n) := by
  intro hfix
  have htests : Tests θ h q := act.tests oθ (agree_refl θ q) hhθ eqh
  have hqsn : ∀ n, n ∈ omega V → app q (app s n) = app s n := fun n hn =>
    htests.fixed oh (th.kwf oh) (w.each n hn) (hbnd n hn) (hfix n hn)
  have hqs : app q s = s := htests.2 s w.list hqsn
  exact twinSeries_no_fixing_lower od oh th dh md me kl agree w m eqh hqs hx hmove

/-- Ordinal-sequence Call #2 at `δ`: fixing `h` and a countable ordinal sequence `r : ω → θ`
instead of `s ∈ P²(h)`. -/
def OrdSeqCall2 (δ : V) : Prop :=
  ∀ h θ r, Ord h → Thin h → Ord θ → h ∈ θ → δ ⊆ h → IsFun r (omega V) θ →
    ∃ q c, CriticalAt q c ∧ c ∈ δ ∧
      Action θ q ∧ LowerMap (succ h) (localRecord (succ h)) q ∧
      app q h = h ∧ ∀ n, n ∈ omega V → app q (app r n) = app r n

/-- **HEADLINE THEOREM 2E' (Pure-`ZF` Two-Call Refutation With Ordinal Sequences Only — ZERO `OneExtendible`, ZERO `UA_wf`):**
`Call1Holds δ ∧ OrdSeqCall2 δ` is unconditionally refuted in pure `ZF`! -/
theorem no_twoCall_ordSeq : ¬ ∃ δ : V, Call1Holds δ ∧ OrdSeqCall2 δ := by
  rintro ⟨δ, h1, h2⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := h1.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨θ, oθ, tθ, hhθ⟩ := exists_thin_above oh
  have hkrFun : IsFun (kRank h h) (KW h h) θ := th.bound oh tθ oθ hhθ
  have hbnd : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ θ :=
    fun n hn => hkrFun.app (w.each n hn)
  let r := graph (omega V) (fun n => app (kRank h h) (app s n))
  have dr : T₁ (fun n => app (kRank h h) (app s n)) := by definable
  have hr_fun : IsFun r (omega V) θ := isFun_graph dr hbnd
  obtain ⟨q, c, cqc, hcδ, act, m, eqh, hqr⟩ :=
    h2 h θ r oh th oθ hhθ (oh.mem_subset dh) hr_fun
  refine twoMaps_no_rank_seq_fixing h1.1 oh th dh md me kl agree w oθ hhθ hbnd act m eqh hcδ cqc.2.1 ?_
  intro n hn
  have h1' := hqr n hn
  rwa [app_graph dr hn] at h1'

/-! ### Orbit Propagation, Infinite Aperiodicity, and Universal Orbit Intersection Containment -/

/-- Every finite iterate `iterGraph M q k` of an `Elementary M q` is again `Elementary M`. -/
theorem Elementary.iterGraph_elementary {M q : V} (eq : Elementary M q) (k : Nat) :
    Elementary M (iterGraph M q k) := by
  have df : T₁ (iterApp q k) := iterApp_df q k
  have hcl : ∀ x, x ∈ M → iterApp q k x ∈ M := iterApp_mem_of_selfMap eq.1 k
  have ev : ∀ x, x ∈ M → app (iterGraph M q k) x = iterApp q k x := fun _ hx => app_graph df hx
  refine ⟨isFun_graph df hcl, ?_⟩
  intro ι φ v hv
  have hfun : (fun i => app (iterGraph M q k) (v i)) = (fun i => iterApp q k (v i)) := by
    funext i; exact ev (v i) (hv i)
  rw [hfun]
  clear df hcl ev hfun
  induction k with
  | zero => rfl
  | succ n ih =>
    exact ih.trans (eq.2 φ (fun i => iterApp q n (v i))
      (fun i => iterApp_mem_of_selfMap eq.1 n (v i) (hv i)))

/-- Environment assigning `(x_0,…,x_{k-1})`, `(p(x_0),…,p(x_{k-1}))`, and `(M, N, p)`. -/
def pairEnv (M N p : V) {k : Nat} (w : Fin k → V) : Fin k ⊕ Fin k ⊕ Fin 3 → V
  | .inl i => w i
  | .inr (.inl i) => app p (w i)
  | .inr (.inr ⟨0, _⟩) => M
  | .inr (.inr ⟨1, _⟩) => N
  | .inr (.inr ⟨2, _⟩) => p

/-- Recursively quantify `∀ x_i ∈ M, ∀ y_i ∈ N, op x_i y_i ∈ p → ...` down to 3 free variables `(M, N, p)`. -/
def wrapPairs : {k : Nat} → Formula (Fin k ⊕ Fin k ⊕ Fin 3) → Formula (Fin 3)
  | 0, body => body.ren fun
      | .inl i => i.elim0
      | .inr (.inl i) => i.elim0
      | .inr (.inr c) => c
  | k + 1, body =>
      let mapStep : Fin (k + 1) ⊕ Fin (k + 1) ⊕ Fin 3 →
          Option (Option (Fin k ⊕ Fin k ⊕ Fin 3)) := fun
        | .inl i => Fin.cases (some none) (fun j => some (some (.inl j))) i
        | .inr (.inl i) => Fin.cases none (fun j => some (some (.inr (.inl j)))) i
        | .inr (.inr c) => some (some (.inr (.inr c)))
      let inner : Formula (Fin k ⊕ Fin k ⊕ Fin 3) :=
        Formula.all <| Formula.imp (Formula.mem none (some (.inr (.inr ⟨0, by omega⟩)))) <|
          Formula.all <| Formula.imp (Formula.mem none (some (some (.inr (.inr ⟨1, by omega⟩))))) <|
            Formula.imp (opMemSatF (some (some (.inr (.inr ⟨2, by omega⟩)))) (some none) none)
              (body.ren mapStep)
      wrapPairs inner

theorem wrapPairs_spec {T M N p : V} (hT : TransSet T)
    (hupT : ∀ x y, x ∈ T → y ∈ T → up x y ∈ T)
    (hMT : M ∈ T) (hNT : N ∈ T) (hpT : p ∈ T) (hpFun : IsFun p M N) :
    ∀ {k : Nat} (body : Formula (Fin k ⊕ Fin k ⊕ Fin 3)),
      (wrapPairs body).sat T (fun c : Fin 3 => match c with | ⟨0, _⟩ => M | ⟨1, _⟩ => N | ⟨2, _⟩ => p) ↔
        ∀ w : Fin k → V, (∀ i, w i ∈ M) → body.sat T (pairEnv M N p w) := by
  intro k
  induction k with
  | zero =>
    intro body
    simp only [wrapPairs]
    constructor
    · intro h w _
      have he : ∀ i, i ∈ Bk.Audit.names body →
          (fun c : Fin 3 => match c with | ⟨0, _⟩ => M | ⟨1, _⟩ => N | ⟨2, _⟩ => p)
            (match i with | .inl j => j.elim0 | .inr (.inl j) => j.elim0 | .inr (.inr c) => c) =
          pairEnv M N p w i := fun i _ => by
        cases i with
        | inl j => exact j.elim0
        | inr s => cases s with
          | inl j => exact j.elim0
          | inr c => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      exact (Bk.Audit.sat_ren_names T body _ he).mp h
    · intro h
      have he : ∀ i, i ∈ Bk.Audit.names body →
          (fun c : Fin 3 => match c with | ⟨0, _⟩ => M | ⟨1, _⟩ => N | ⟨2, _⟩ => p)
            (match i with | .inl j => j.elim0 | .inr (.inl j) => j.elim0 | .inr (.inr c) => c) =
          pairEnv M N p Fin.elim0 i := fun i _ => by
        cases i with
        | inl j => exact j.elim0
        | inr s => cases s with
          | inl j => exact j.elim0
          | inr c => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      exact (Bk.Audit.sat_ren_names T body _ he).mpr (h Fin.elim0 (fun j => j.elim0))
  | succ k ih =>
    intro body
    dsimp only [wrapPairs]
    rw [ih]
    constructor
    · intro h w hw
      let w' : Fin k → V := fun j => w j.succ
      have hw' : ∀ j, w' j ∈ M := fun j => hw j.succ
      have h1 := h w' hw'
      simp only [Formula.sat, Formula.sat_imp, extendEnv, pairEnv] at h1
      have hxM : w 0 ∈ M := hw 0
      have hxT : w 0 ∈ T := hT M hMT _ hxM
      have hyN : app p (w 0) ∈ N := hpFun.app hxM
      have hyT : app p (w 0) ∈ T := hT N hNT _ hyN
      have hop : (opMemSatF (some (some (Sum.inr (Sum.inr (⟨2, by omega⟩ : Fin 3))))) (some none) none).sat T
          (extendEnv (extendEnv (pairEnv M N p w') (w 0)) (app p (w 0))) :=
        (opMemSatF_spec hT hupT (f := some (some (Sum.inr (Sum.inr (⟨2, by omega⟩ : Fin 3))))) (a := some none) (b := none)
          (v := extendEnv (extendEnv (pairEnv M N p w') (w 0)) (app p (w 0))) hpT hxT hyT).mpr
          (hpFun.op_mem.mpr ⟨hxM, rfl⟩)
      have h2 := h1 (w 0) hxT hxM (app p (w 0)) hyT hyN hop
      have he : ∀ i, i ∈ Bk.Audit.names body →
          extendEnv (extendEnv (pairEnv M N p w') (w 0)) (app p (w 0))
            (match i with
              | .inl i => Fin.cases (some none) (fun j => some (some (.inl j))) i
              | .inr (.inl i) => Fin.cases none (fun j => some (some (.inr (.inl j)))) i
              | .inr (.inr c) => some (some (.inr (.inr c)))) =
          pairEnv M N p w i := fun i _ => by
        cases i with
        | inl j =>
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro j'; rfl
        | inr s => cases s with
          | inl j =>
            refine Fin.cases ?_ ?_ j
            · rfl
            · intro j'; rfl
          | inr c => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      exact (Bk.Audit.sat_ren_names T body _ he).mp h2
    · intro h w' hw'
      simp only [Formula.sat, Formula.sat_imp, extendEnv, pairEnv]
      intro x hxT hxM y hyT _ hop
      have hopy : op x y ∈ p :=
        (opMemSatF_spec hT hupT (f := some (some (Sum.inr (Sum.inr (⟨2, by omega⟩ : Fin 3))))) (a := some none) (b := none)
          (v := extendEnv (extendEnv (pairEnv M N p w') x) y) hpT hxT hyT).mp hop
      have hy_eq : y = app p x := (hpFun.op_mem.mp hopy).2
      subst hy_eq
      let w : Fin (k + 1) → V := Fin.cases x w'
      have hw : ∀ j, w j ∈ M := Fin.cases hxM hw'
      have he : ∀ i, i ∈ Bk.Audit.names body →
          extendEnv (extendEnv (pairEnv M N p w') x) (app p x)
            (match i with
              | .inl i => Fin.cases (some none) (fun j => some (some (.inl j))) i
              | .inr (.inl i) => Fin.cases none (fun j => some (some (.inr (.inl j)))) i
              | .inr (.inr c) => some (some (.inr (.inr c)))) =
          pairEnv M N p w i := fun i _ => by
        cases i with
        | inl j =>
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro j'; rfl
        | inr s => cases s with
          | inl j =>
            refine Fin.cases ?_ ?_ j
            · rfl
            · intro j'; rfl
          | inr c => match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      exact (Bk.Audit.sat_ren_names T body _ he).mpr (h w hw)

/-- Transport ANY `ElemEmb M N p` across an ambient `Elementary T k` to `ElemEmb (k M) (k N) (k p)`! -/
theorem Elementary.transport_elemEmb {T M N p d k : V} (hT : TransSet T)
    (hupT : ∀ x y, x ∈ T → y ∈ T → up x y ∈ T)
    (hMT : M ∈ T) (hNT : N ∈ T) (hpT : p ∈ T) (hdM : d ∈ M)
    (ep : ElemEmb M N p) (ek : Elementary T k)
    (hkpFun : IsFun (app k p) (app k M) (app k N)) :
    ElemEmb (app k M) (app k N) (app k p) := by
  refine ⟨hkpFun, ?_⟩
  have hkdM : app k d ∈ app k M := ((ek.fragment hT).preserves (hT M hMT d hdM) hMT).mp hdM
  intro ι φ v hv
  obtain ⟨n, r, w, hw, hwM⟩ := Bk.Audit.compress (Bk.Audit.names φ) v (fun u => u ∈ app k M) hv (app k d) hkdM
  let ψ : Formula (Fin n) := φ.ren r
  let body : Formula (Fin n ⊕ Fin n ⊕ Fin 3) :=
    (Bk.Audit.relativize ψ (Sum.inr (Sum.inr ⟨0, by omega⟩)) Sum.inl).equiv
      (Bk.Audit.relativize ψ (Sum.inr (Sum.inr ⟨1, by omega⟩)) (fun i => Sum.inr (Sum.inl i)))
  let v3 : Fin 3 → V := fun c => match c with | ⟨0, _⟩ => M | ⟨1, _⟩ => N | ⟨2, _⟩ => p
  have hv3 : ∀ c, v3 c ∈ T := fun c => match c with | ⟨0, _⟩ => hMT | ⟨1, _⟩ => hNT | ⟨2, _⟩ => hpT
  have hsat_src : (wrapPairs body).sat T v3 := by
    rw [wrapPairs_spec hT hupT hMT hNT hpT ep.1 body]
    intro u hu
    simp only [body, Formula.sat_equiv]
    rw [sat_relativize_mem hT hMT ψ (v := u) (w := pairEnv M N p u)
          (Sum.inr (Sum.inr ⟨0, by omega⟩)) Sum.inl rfl (fun _ => rfl),
        sat_relativize_mem hT hNT ψ (v := fun i => app p (u i)) (w := pairEnv M N p u)
          (Sum.inr (Sum.inr ⟨1, by omega⟩)) (fun i => Sum.inr (Sum.inl i)) rfl (fun _ => rfl)]
    exact ep.2 ψ u hu
  have hsat_dst := (ek.2 (wrapPairs body) v3 hv3).mp hsat_src
  have hfun3 : (fun c => app k (v3 c)) =
      (fun c : Fin 3 => match c with | ⟨0, _⟩ => app k M | ⟨1, _⟩ => app k N | ⟨2, _⟩ => app k p) := by
    funext c; match c with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun3] at hsat_dst
  have hkp_all := (wrapPairs_spec hT hupT (ek.1.app hMT) (ek.1.app hNT) (ek.1.app hpT) hkpFun body).mp hsat_dst w hwM
  simp only [body, Formula.sat_equiv] at hkp_all
  rw [sat_relativize_mem hT (ek.1.app hMT) ψ (v := w) (w := pairEnv (app k M) (app k N) (app k p) w)
        (Sum.inr (Sum.inr ⟨0, by omega⟩)) Sum.inl rfl (fun _ => rfl),
      sat_relativize_mem hT (ek.1.app hNT) ψ (v := fun i => app (app k p) (w i))
        (w := pairEnv (app k M) (app k N) (app k p) w)
        (Sum.inr (Sum.inr ⟨1, by omega⟩)) (fun i => Sum.inr (Sum.inl i)) rfl (fun _ => rfl)] at hkp_all
  have hmoved : ∀ i, i ∈ Bk.Audit.names φ → app (app k p) (w (r i)) = app (app k p) (v i) :=
    fun i hi => congrArg (app (app k p)) (hw i hi)
  exact (Bk.Audit.sat_ren_names (app k M) φ r hw).symm.trans
    (hkp_all.trans (Bk.Audit.sat_ren_names (app k N) φ r hmoved))

/-- One-step transport of a 1-extendible witness `(H, p)` and its canonical series `oneExtSeries κ p`
along any `k : V_τ ≺ V_τ` (`H ∈ τ`, `k(κ) = κ`). -/
theorem oneExt_step_transport {τ κ H p k : V} (cτ : ClosedRank τ) (hHτ : H ∈ τ)
    (ek : Elementary (vRank τ) k) (hkκ : app k κ = κ)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    app k H ∈ τ ∧ Ord (app k H) ∧
    ElemEmb (vRank (succ κ)) (vRank (succ (app k H))) (app k p) ∧
    CriticalAt (app k p) κ ∧
    oneExtSeries κ (app k p) = app k (oneExtSeries κ p) := by
  obtain ⟨hpκ, hκH, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨hb0, hb_in, hs_app, hb_step, hs_each, hs_list⟩ := oneExt_props oκ oH ep cp
  have hM : IsVModel (vRank τ) := Or.inl ⟨τ, cτ, rfl⟩
  have hT : TransSet (vRank τ) := trans_vRank cτ.ord
  have hcl := vRank_limit_closed cτ.ord cτ.omega_mem cτ.limit
  have hupT : ∀ x y, x ∈ vRank τ → y ∈ vRank τ → up x y ∈ vRank τ := fun _ _ hx hy => hcl.2.1 hx hy
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hHτ hκH
  have hskτ : succ κ ∈ τ := cτ.limit κ hκτ
  have hsHτ : succ H ∈ τ := cτ.limit H hHτ
  have hκM : κ ∈ vRank τ := ord_mem_vRank cτ.ord hκτ
  have hHM : H ∈ vRank τ := ord_mem_vRank cτ.ord hHτ
  have hskM : succ κ ∈ vRank τ := ord_mem_vRank cτ.ord hskτ
  have hsHM : succ H ∈ vRank τ := ord_mem_vRank cτ.ord hsHτ
  have hVskM : vRank (succ κ) ∈ vRank τ := vRank_mem_vRank cτ.ord hskτ
  have hVsHM : vRank (succ H) ∈ vRank τ := vRank_mem_vRank cτ.ord hsHτ
  have hpM : p ∈ vRank τ :=
    ((IsClosedV.inBase ⟨τ, cτ, rfl⟩ hVskM).fun_inBase (IsClosedV.inBase ⟨τ, cτ, rfl⟩ hVsHM) ep.1).mem
  have hprops := ek.vRank_props cτ
  have hkHτ : app k H ∈ τ := (hprops.1 H hHτ).1
  have okH : Ord (app k H) := cτ.ord.mem hkHτ
  have hk_succ : ∀ x, x ∈ vRank τ → succ x ∈ vRank τ → app k (succ x) = succ (app k x) := fun x hx hsx =>
    (UP.emb2 (p := fun _ a b => b = succ a) (UP.isSucc isV_trans_9A UT.last.old .last) hM hM ek.toElemEmb hx hsx).mp rfl
  have hksk : app k (succ κ) = succ κ := by rw [hk_succ κ hκM hskM, hkκ]
  have hksH : app k (succ H) = succ (app k H) := hk_succ H hHM hsHM
  have hkVsk : app k (vRank (succ κ)) = vRank (succ κ) := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hM hM ek.toElemEmb hskM hVskM).mp
      ((isVRankM_iff hM oκ.succ hskM hVskM).mpr rfl)
    rw [hksk] at h1
    exact (isVRankM_iff hM oκ.succ hskM (ek.1.app hVskM)).mp h1
  have hkVsH : app k (vRank (succ H)) = vRank (succ (app k H)) := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hM hM ek.toElemEmb hsHM hVsHM).mp
      ((isVRankM_iff hM oH.succ hsHM hVsHM).mpr rfl)
    rw [hksH] at h1
    exact (isVRankM_iff hM okH.succ (ord_mem_vRank cτ.ord (cτ.limit _ hkHτ)) (ek.1.app hVsHM)).mp h1
  have hkpFun : IsFun (app k p) (vRank (succ κ)) (vRank (succ (app k H))) := by
    have h1 := (elemEmb_isV_fun hM hM ek.toElemEmb hpM hVskM hVsHM).mp ep.1
    rwa [hkVsk, hkVsH] at h1
  have ekp : ElemEmb (vRank (succ κ)) (vRank (succ (app k H))) (app k p) := by
    have h1 := ek.transport_elemEmb hT hupT hVskM hVsHM hpM (ord_mem_vRank oκ.succ (self_mem_succ κ)) ep
      (by rw [hkVsk, hkVsH]; exact hkpFun)
    rwa [hkVsk, hkVsH] at h1
  have ckp : CriticalAt (app k p) κ := by
    refine ⟨oκ, ?_, ?_⟩
    · have hop := (elemEmb_isV_opMem hM hM ek.toElemEmb hpM hκM hHM).mp
        (ep.1.op_mem.mpr ⟨ord_mem_vRank oκ.succ (self_mem_succ κ), hpκ.symm⟩)
      rw [hkκ] at hop
      have hval : app (app k p) κ = app k H := (hkpFun.op_mem.mp hop).2.symm
      have hκ_lt : κ ∈ app k H := by
        have h := (ek.fragment hT).preserves hκM hHM |>.mp hκH
        rwa [hkκ] at h
      rw [hval]; exact fun h => mem_not_self κ (h ▸ hκ_lt)
    · let fixF : Formula Bool :=
        Formula.all ((Formula.mem none (some true)).imp (opMemSatF (some false) none none))
      have hsat : fixF.sat (vRank τ) (env2 κ p) := by
        simp only [fixF, Formula.sat, Formula.sat_imp, extendEnv, env2]
        intro x hxT hxκ
        exact (opMemSatF_spec hT hupT (f := some false) (a := none) (b := none)
          (v := extendEnv (env2 κ p) x) hpM hxT hxT).mpr
          (ep.1.op_mem.mpr ⟨ord_mem_vRank oκ.succ (mem_succ.mpr (.inl hxκ)), (cp.2.2 x hxκ).symm⟩)
      have hksat := (ek.2 fixF (env2 κ p) (env2_in hκM hpM)).mp hsat
      have hfun : (fun b => app k (env2 κ p b)) = env2 κ (app k p) := by
        funext b; cases b <;> simp [env2, hkκ]
      rw [hfun] at hksat
      simp only [fixF, Formula.sat, Formula.sat_imp, extendEnv, env2] at hksat
      intro x hxκ
      have hxT : x ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans hκτ hxκ)
      have hop := (opMemSatF_spec hT hupT (f := some false) (a := none) (b := none)
        (v := extendEnv (env2 κ (app k p)) x) (ek.1.app hpM) hxT hxT).mp (hksat x hxT hxκ)
      exact (hkpFun.op_mem.mp hop).2.symm
  -- Transport `trace p κ y` for all `y ∈ H`, then `oneExtSeed` and `oneExtSeries`!
  have htrace_tr : ∀ y, y ∈ H → app k (trace p κ y) = trace (app k p) κ (app k y) := by
    intro y hyH
    have hyM : y ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans hHτ hyH)
    have htrM : trace p κ y ∈ vRank τ :=
      hcl.2.2.2.2 (hcl.2.2.2.1 hκM) (fun A hA => mem_pow.mpr ((mem_trace.mp hA).1))
    let trF : Formula (Fin 4) :=
      Formula.all ((Formula.mem none (some ⟨3, by omega⟩)).equiv
        ((subSatF none (some ⟨0, by omega⟩)).and
          (exSat ((opMemSatF (some (some ⟨1, by omega⟩)) (some none) none).and
            (Formula.mem (some (some ⟨2, by omega⟩)) none)))))
    let v4 : Fin 4 → V := fun i => match i with
      | ⟨0, _⟩ => κ | ⟨1, _⟩ => p | ⟨2, _⟩ => y | ⟨3, _⟩ => trace p κ y
    have hv4 : ∀ i, v4 i ∈ vRank τ := fun i => match i with
      | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hpM | ⟨2, _⟩ => hyM | ⟨3, _⟩ => htrM
    have hsat : trF.sat (vRank τ) v4 := by
      simp only [trF, Formula.sat, Formula.sat_equiv, Formula.sat_ex, extendEnv, v4]
      intro A hAM
      rw [mem_trace, subSatF_spec hT (x := none) (y := some (⟨0, by omega⟩ : Fin 4)) (v := extendEnv v4 A) hAM]
      simp only [extendEnv, v4]
      constructor
      · rintro ⟨hAκ, hy_in⟩
        have hAV : A ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hAκ z hz)
        have hpAM : app p A ∈ vRank τ := hT _ hVsHM _ (ep.1.app hAV)
        refine ⟨hAκ, app p A, hpAM, ?_, hy_in⟩
        exact (opMemSatF_spec hT hupT (f := some (some (⟨1, by omega⟩ : Fin 4))) (a := some none) (b := none)
          (v := extendEnv (extendEnv v4 A) (app p A)) hpM hAM hpAM).mpr (ep.1.op_mem.mpr ⟨hAV, rfl⟩)
      · rintro ⟨hAκ, B, hBM, hop, hyB⟩
        have hopy := (opMemSatF_spec hT hupT (f := some (some (⟨1, by omega⟩ : Fin 4))) (a := some none) (b := none)
          (v := extendEnv (extendEnv v4 A) B) hpM hAM hBM).mp hop
        have hB_eq : B = app p A := (ep.1.op_mem.mp hopy).2
        exact ⟨hAκ, hB_eq ▸ hyB⟩
    have hksat := (ek.2 trF v4 hv4).mp hsat
    let kv4 : Fin 4 → V := fun i => match i with
      | ⟨0, _⟩ => κ | ⟨1, _⟩ => app k p | ⟨2, _⟩ => app k y | ⟨3, _⟩ => app k (trace p κ y)
    have hfun4 : (fun i => app k (v4 i)) = kv4 := by
      funext i; match i with | ⟨0, _⟩ => exact hkκ | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hfun4] at hksat
    simp only [trF, Formula.sat, Formula.sat_equiv, Formula.sat_ex, extendEnv] at hksat
    apply ext; intro A
    rw [mem_trace]
    by_cases hAM : A ∈ vRank τ
    · have hA1 := hksat A hAM
      rw [subSatF_spec hT (x := none) (y := some (⟨0, by omega⟩ : Fin 4)) (v := extendEnv kv4 A) hAM] at hA1
      simp only [extendEnv, kv4] at hA1
      rw [hA1]
      constructor
      · rintro ⟨hAκ, B, hBM, hop, hyB⟩
        have hopy := (opMemSatF_spec hT hupT (f := some (some (⟨1, by omega⟩ : Fin 4))) (a := some none) (b := none)
          (v := extendEnv (extendEnv kv4 A) B) (ek.1.app hpM) hAM hBM).mp hop
        have hB_eq : B = app (app k p) A := (hkpFun.op_mem.mp hopy).2
        exact ⟨hAκ, hB_eq ▸ hyB⟩
      · rintro ⟨hAκ, hy_in⟩
        have hAV : A ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hAκ z hz)
        have hkpAM : app (app k p) A ∈ vRank τ :=
          hT _ (hkVsH ▸ ek.1.app hVsHM) _ (hkpFun.app hAV)
        refine ⟨hAκ, app (app k p) A, hkpAM, ?_, hy_in⟩
        exact (opMemSatF_spec hT hupT (f := some (some (⟨1, by omega⟩ : Fin 4))) (a := some none) (b := none)
          (v := extendEnv (extendEnv kv4 A) (app (app k p) A)) (ek.1.app hpM) hAM hkpAM).mpr
          (hkpFun.op_mem.mpr ⟨hAV, rfl⟩)
    · constructor
      · intro h; exact (hAM (hT _ (ek.1.app htrM) A h)).elim
      · rintro ⟨hAκ, _⟩
        exact (hAM (hT _ hVskM A ((mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hAκ z hz)))).elim
  obtain ⟨hkTests, _⟩ := (ek.smallRowGood cτ).2.2 cτ κ hκτ hkκ
  obtain ⟨hkD, _⟩ := hkTests cκ.thin
  obtain ⟨hb0', _, hs_app', hb_step', _, hs_list'⟩ := oneExt_props oκ okH ekp ckp
  have hseed_tr : ∀ n, n ∈ omega V → app (oneExtSeed κ (app k p)) n = app k (app (oneExtSeed κ p) n) := by
    refine omega_induction (fun n => app (oneExtSeed κ (app k p)) n = app k (app (oneExtSeed κ p) n))
      (by unfold oneExtSeed oneExtStep; definable) ?_ ?_
    · rw [hb0', hb0, hkκ]
    · intro n hn ih
      rw [hb_step' n hn, hs_app' n hn, ih, ← htrace_tr _ (hb_in n hn), ← hs_app n hn]
      rw [(hkD _ (hs_each n hn)).2.2.symm, ← hb_step n hn]
  have hsM : oneExtSeries κ p ∈ vRank τ :=
    ((IsClosedV.inBase ⟨τ, cτ, rfl⟩ (ord_mem_vRank cτ.ord cτ.omega_mem)).fun_inBase
      (IsClosedV.inBase ⟨τ, cτ, rfl⟩ (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))) hs_list).mem
  have hks_fun : IsFun (app k (oneExtSeries κ p)) (omega V) (pow (pow κ)) := by
    have hωM : omega V ∈ vRank τ := ord_mem_vRank cτ.ord cτ.omega_mem
    have hp2M : pow (pow κ) ∈ vRank τ := hcl.2.2.2.1 (hcl.2.2.2.1 hκM)
    have h1 := (elemEmb_isV_fun hM hM ek.toElemEmb hsM hωM hp2M).mp hs_list
    have hVsub : ∀ (M : V), IsVModel M → ∀ x y, x ∈ M → y ⊆ x → y ∈ M := fun M hMM x y hx hy => by
      rcases hMM with ⟨α, cα, rfl⟩ | ⟨α, cα, rfl⟩
      · exact (vRank_limit_closed cα.ord cα.omega_mem cα.limit).2.2.2.2 hx hy
      · exact (mem_vRank_succ_iff cα.ord).mpr fun z hz => (mem_vRank_succ_iff cα.ord).mp hx z (hy z hz)
    have hpow_k : ∀ x, x ∈ vRank τ → app k (pow x) = pow (app k x) := fun x hx =>
      (UP.emb2 (p := fun _ a b => b = pow a)
        (UP.isPow isV_trans_9A hVsub UT.last.old .last) hM hM ek.toElemEmb hx (hcl.2.2.2.1 hx)).mp rfl
    have hkω : app k (omega V) = omega V :=
      (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isV_trans_9A .last) hM hM ek.toElemEmb hωM).mp rfl
    rw [hkω, hpow_k (pow κ) (hcl.2.2.2.1 hκM), hpow_k κ hκM, hkκ] at h1
    exact h1
  have hs_eq : oneExtSeries κ (app k p) = app k (oneExtSeries κ p) := by
    apply IsFun.ext hs_list' hks_fun
    intro n hn
    have hnM : n ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans cτ.omega_mem hn)
    have hsnM : app (oneExtSeries κ p) n ∈ vRank τ :=
      hcl.2.2.2.2 (hcl.2.2.2.1 hκM) (fun A hA => (ultra_of_mem_KW (hs_each n hn)).1 A hA)
    have hop := (elemEmb_isV_opMem hM hM ek.toElemEmb hsM hnM hsnM).mp (hs_list.op_mem.mpr ⟨hn, rfl⟩)
    rw [hprops.2.1 n hn] at hop
    have hk_app : app (app k (oneExtSeries κ p)) n = app k (app (oneExtSeries κ p) n) :=
      (hks_fun.op_mem.mp hop).2.symm
    rw [hk_app, hs_app' n hn, hseed_tr n hn, ← htrace_tr _ (hb_in n hn), ← hs_app n hn]
  exact ⟨hkHτ, okH, ekp, ckp, hs_eq⟩

/-- **HEADLINE THEOREM 2F (Orbit Propagation, Infinite Aperiodicity, and Universal Orbit Intersection Containment):**
Under any `k : V_τ ≺ V_τ` (`ClosedRank τ`, `H ∈ τ`, `crit(k) < κ`, `k(κ) = κ`) acting on a
1-extendible witness `(H, p)` at `κ`:
1. Every iterate `k^m(p)` (`m : Nat`) is a 1-extendible witness at `κ` with target `k^m(H)` and
   canonical series `oneExtSeries κ (k^m(p)) = k^m(oneExtSeries κ p)`.
2. The orbit `{k^m(oneExtSeries κ p) : m : Nat}` is **INFINITE AND APERIODIC** (all pairwise distinct!).
3. Every non-trivial `q : V_κ ≺ V_κ` moving an ordinal below `κ` satisfies
   `movedSet q κ ∈ ⋂_{m < ω} ⋃_{n ∈ ω} k^m(oneExtSeries κ p)(n)`! -/
theorem oneExtendible_orbit_intersection_and_aperiodic {τ κ H p k c : V}
    (cτ : ClosedRank τ) (hHτ : H ∈ τ)
    (ek : Elementary (vRank τ) k) (ck : CriticalAt k c) (hcκ : c ∈ κ) (hkκ : app k κ = κ)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    (∀ m : Nat, iterApp k m H ∈ τ ∧ Ord (iterApp k m H) ∧
      ElemEmb (vRank (succ κ)) (vRank (succ (iterApp k m H))) (iterApp k m p) ∧
      CriticalAt (iterApp k m p) κ ∧
      oneExtSeries κ (iterApp k m p) = iterApp k m (oneExtSeries κ p)) ∧
    (∀ m n : Nat, m ≠ n → iterApp k m (oneExtSeries κ p) ≠ iterApp k n (oneExtSeries κ p)) ∧
    (∀ q x, Elementary (vRank κ) q → x ∈ κ → app q x ≠ x →
      ∀ m : Nat, ∃ n, n ∈ omega V ∧ movedSet q κ ∈ app (iterApp k m (oneExtSeries κ p)) n) := by
  have horb : ∀ m : Nat, iterApp k m H ∈ τ ∧ Ord (iterApp k m H) ∧
      ElemEmb (vRank (succ κ)) (vRank (succ (iterApp k m H))) (iterApp k m p) ∧
      CriticalAt (iterApp k m p) κ ∧
      oneExtSeries κ (iterApp k m p) = iterApp k m (oneExtSeries κ p) := by
    intro m
    induction m with
    | zero => exact ⟨hHτ, oH, ep, cp, rfl⟩
    | succ n ih =>
      obtain ⟨hHnτ, oHn, epn, cpn, hsn⟩ := ih
      obtain ⟨h1, h2, h3, h4, h5⟩ := oneExt_step_transport cτ hHnτ ek hkκ oκ oHn epn cpn
      exact ⟨h1, h2, h3, h4, h5.trans (congrArg (app k) hsn)⟩
  have haper : ∀ m n : Nat, m ≠ n → iterApp k m (oneExtSeries κ p) ≠ iterApp k n (oneExtSeries κ p) := by
    have hno_period : ∀ r : Nat, iterApp k (r + 1) (oneExtSeries κ p) ≠ oneExtSeries κ p := by
      intro r hper
      let kr := iterGraph (vRank τ) k (r + 1)
      have ekr : Elementary (vRank τ) kr := ek.iterGraph_elementary (r + 1)
      have hkr_app : ∀ x, x ∈ vRank τ → app kr x = iterApp k (r + 1) x :=
        fun _ hx => app_graph (iterApp_df k (r + 1)) hx
      have hκH : κ ∈ H := (OneExtendible.props oκ oH ep cp).2.1
      have hκτ : κ ∈ τ := cτ.ord.mem_trans hHτ hκH
      have hT : TransSet (vRank τ) := trans_vRank cτ.ord
      have hcl := vRank_limit_closed cτ.ord cτ.omega_mem cτ.limit
      have hκM : κ ∈ vRank τ := ord_mem_vRank cτ.ord hκτ
      have hcτ : c ∈ τ := cτ.ord.mem_trans hκτ hcκ
      have hcM : c ∈ vRank τ := ord_mem_vRank cτ.ord hcτ
      have hkrκ : app kr κ = κ := by
        rw [hkr_app κ hκM]
        clear hkr_app ekr hper
        induction r with
        | zero => exact hkκ
        | succ n ih => change app k (iterApp k (n + 1) κ) = κ; rw [ih, hkκ]
      have hkr_move : app kr c ≠ c := by
        rw [hkr_app c hcM]
        have hlt : iterApp k (r + 1) c ∈ τ ∧ c ∈ iterApp k (r + 1) c := by
          have hprops := ek.vRank_props cτ
          have hc_lt : c ∈ app k c := (hprops.1 c hcτ).2.resolve_left (Ne.symm ck.2.1)
          clear hkr_app ekr hper hkrκ
          induction r with
          | zero => exact ⟨(hprops.1 c hcτ).1, hc_lt⟩
          | succ n ih =>
            obtain ⟨hnτ, hclt⟩ := ih
            have hstep := hprops.1 (iterApp k (n + 1) c) hnτ
            refine ⟨hstep.1, ?_⟩
            change c ∈ app k (iterApp k (n + 1) c)
            rcases hstep.2 with heq | hgt
            · rw [← heq]; exact hclt
            · exact (cτ.ord.mem hstep.1).mem_trans hgt hclt
        intro h; rw [h] at hlt; exact mem_not_self c hlt.2
      obtain ⟨_, _, _, _, hs_each, hs_list⟩ := oneExt_props oκ oH ep cp
      have hsM : oneExtSeries κ p ∈ vRank τ :=
        ((IsClosedV.inBase ⟨τ, cτ, rfl⟩ (ord_mem_vRank cτ.ord cτ.omega_mem)).fun_inBase
          (IsClosedV.inBase ⟨τ, cτ, rfl⟩ (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))) hs_list).mem
      have hkr_s : app kr (oneExtSeries κ p) = oneExtSeries κ p := by
        rw [hkr_app _ hsM]; exact hper
      obtain ⟨hkrTests, _⟩ := (ekr.smallRowGood cτ).2.2 cτ κ hκτ hkrκ
      obtain ⟨hkrD, _⟩ := hkrTests (OneExtendible.props oκ oH ep cp).2.2.2.1.thin
      have hkr_sn : ∀ n, n ∈ omega V → app kr (app (oneExtSeries κ p) n) = app (oneExtSeries κ p) n := by
        intro n hn
        have hnM : n ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans cτ.omega_mem hn)
        have hsnM : app (oneExtSeries κ p) n ∈ vRank τ :=
          hcl.2.2.2.2 (hcl.2.2.2.1 hκM) (fun A hA => (ultra_of_mem_KW (hs_each n hn)).1 A hA)
        have hM : IsVModel (vRank τ) := Or.inl ⟨τ, cτ, rfl⟩
        have hop := (elemEmb_isV_opMem hM hM ekr.toElemEmb hsM hnM hsnM).mp (hs_list.op_mem.mpr ⟨hn, rfl⟩)
        rw [hkr_s, (ekr.vRank_props cτ).2.1 n hn] at hop
        exact (hs_list.op_mem.mp hop).2
      let q0 := graph (vRank κ) (app kr)
      have hq0_app : ∀ x, x ∈ vRank κ → app q0 x = app kr x := fun _ hx => app_graph (by definable) hx
      have eq0 : Elementary (vRank κ) q0 := ekr.restrict_vRank cτ hκτ hkrκ
      have hmv_eq : movedSet q0 κ = movedSet kr κ := by
        apply ext; intro z; rw [mem_movedSet, mem_movedSet]
        exact ⟨fun ⟨hzκ, hlt⟩ => ⟨hzκ, hq0_app z (ord_mem_vRank oκ hzκ) ▸ hlt⟩,
               fun ⟨hzκ, hlt⟩ => ⟨hzκ, (hq0_app z (ord_mem_vRank oκ hzκ)).symm ▸ hlt⟩⟩
      have hq0_pass : Pass κ (oneExtSeries κ p) q0 := by
        intro n hn
        rw [hmv_eq]
        obtain ⟨hml, hkrDkw, _⟩ := hkrD (app (oneExtSeries κ p) n) (hs_each n hn)
        intro hmem
        have hmem' : movedSet kr κ ∈ app kr (app (oneExtSeries κ p) n) := (hkr_sn n hn).symm ▸ hmem
        have hkrel := movedSet_KRel oκ hml (hs_each n hn) hkrDkw hmem'
        rw [hkr_sn n hn] at hkrel
        exact mem_not_self _ (kRank_lt ((OneExtendible.props oκ oH ep cp).2.2.2.1.thin.kwf oκ)
          (hs_each n hn) (hs_each n hn) hkrel)
      have hq0_move : app q0 c ≠ c := by rw [hq0_app c (ord_mem_vRank oκ hcκ)]; exact hkr_move
      exact oneExtendible_empty_pass_obstruction_gen oκ oH ep cp eq0 hcκ hq0_move hq0_pass
    have hκH : κ ∈ H := (OneExtendible.props oκ oH ep cp).2.1
    have hκτ : κ ∈ τ := cτ.ord.mem_trans hHτ hκH
    have hcl := vRank_limit_closed cτ.ord cτ.omega_mem cτ.limit
    have hs_list := (oneExt_props oκ oH ep cp).2.2.2.2.2
    have hsM : oneExtSeries κ p ∈ vRank τ :=
      ((IsClosedV.inBase ⟨τ, cτ, rfl⟩ (ord_mem_vRank cτ.ord cτ.omega_mem)).fun_inBase
        (IsClosedV.inBase ⟨τ, cτ, rfl⟩ (hcl.2.2.2.1 (hcl.2.2.2.1 (ord_mem_vRank cτ.ord hκτ)))) hs_list).mem
    have hcancel : ∀ a d : Nat, iterApp k (a + (d + 1)) (oneExtSeries κ p) = iterApp k a (oneExtSeries κ p) → False := by
      intro a d heq
      have hred : iterApp k (d + 1) (oneExtSeries κ p) = oneExtSeries κ p := by
        induction a with
        | zero => simpa [iterApp] using heq
        | succ m ih =>
          rw [Nat.succ_add] at heq
          have h1 := ((ek.fragment (trans_vRank cτ.ord)).injective
            (iterApp_mem_of_selfMap ek.1 (m + (d + 1)) _ hsM)
            (iterApp_mem_of_selfMap ek.1 m _ hsM)).mpr heq
          exact ih h1
      exact hno_period d hred
    intro m n hne heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdeq : n = m + ((n - m - 1) + 1) := by omega
      rw [hdeq] at heq
      exact hcancel m (n - m - 1) heq.symm
    · have hdeq : m = n + ((m - n - 1) + 1) := by omega
      rw [hdeq] at heq
      exact hcancel n (m - n - 1) heq
  have hinter : ∀ q x, Elementary (vRank κ) q → x ∈ κ → app q x ≠ x →
      ∀ m : Nat, ∃ n, n ∈ omega V ∧ movedSet q κ ∈ app (iterApp k m (oneExtSeries κ p)) n := by
    intro q x eq hx hmove m
    obtain ⟨_, oHm, epm, cpm, hsm⟩ := horb m
    have hnot_pass := oneExtendible_empty_pass_obstruction_gen oκ oHm epm cpm eq hx hmove
    rw [hsm] at hnot_pass
    apply Classical.byContradiction
    intro hno
    exact hnot_pass fun n hn hmem => hno ⟨n, hn, hmem⟩
  exact ⟨horb, haper, hinter⟩

/-! ### Exact Finite-vs-Infinite Ultrafilter Union Barrier (`finite_perm_ultra_union_rejects_movedSet`) -/

/-- For every `r : Nat`, the `movedSet` of `q^(r+1)` on `κ` equals `movedSet q κ`! -/
theorem movedSet_iterGraph_eq {κ q : V} (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) (r : Nat) :
    movedSet (iterGraph (vRank κ) q (r + 1)) κ = movedSet q κ := by
  have hprops := eq.vRank_props cκ
  have hqr_app : ∀ x, x ∈ vRank κ → app (iterGraph (vRank κ) q (r + 1)) x = iterApp q (r + 1) x :=
    fun _ hx => app_graph (iterApp_df q (r + 1)) hx
  have hfix_iter : ∀ x, x ∈ κ → app q x = x → ∀ m : Nat, iterApp q m x = x := by
    intro x _ hfx m
    induction m with
    | zero => rfl
    | succ j ih => change app q (iterApp q j x) = x; rw [ih, hfx]
  have hlt_iter : ∀ x, x ∈ κ → x ∈ app q x → ∀ m : Nat, iterApp q (m + 1) x ∈ κ ∧ x ∈ iterApp q (m + 1) x := by
    intro x hx hlt m
    induction m with
    | zero => exact ⟨(hprops.1 x hx).1, hlt⟩
    | succ j ih =>
      obtain ⟨hjκ, hxlt⟩ := ih
      obtain ⟨hnextκ, hle⟩ := hprops.1 _ hjκ
      refine ⟨hnextκ, ?_⟩
      change x ∈ app q (iterApp q (j + 1) x)
      rcases hle with heq | hgt
      · rw [← heq]; exact hxlt
      · exact (cκ.ord.mem hnextκ).mem_trans hgt hxlt
  apply ext; intro x
  rw [mem_movedSet, mem_movedSet]
  constructor
  · rintro ⟨hxκ, hlt⟩
    rw [hqr_app x (ord_mem_vRank cκ.ord hxκ)] at hlt
    rcases (hprops.1 x hxκ).2 with hfx | hgt
    · rw [hfix_iter x hxκ hfx.symm (r + 1)] at hlt
      exact (mem_not_self x hlt).elim
    · exact ⟨hxκ, hgt⟩
  · rintro ⟨hxκ, hgt⟩
    refine ⟨hxκ, ?_⟩
    rw [hqr_app x (ord_mem_vRank cκ.ord hxκ)]
    exact (hlt_iter x hxκ hgt r).2

/-- Functoriality of `liftFun` on iterates `iterGraph (vRank κ) q k`. -/
theorem liftFun_iterGraph_zero {κ q A : V} (cκ : ClosedRank κ) (hA : A ⊆ κ) :
    liftFun κ (iterGraph (vRank κ) q 0) A = A := by
  apply ext; intro z
  rw [mem_liftFun]
  have hev : ∀ x, x ∈ vRank κ → app (iterGraph (vRank κ) q 0) x = x :=
    fun _ hx => app_graph (iterApp_df q 0) hx
  constructor
  · rintro ⟨ξ, hξ, hz⟩
    have hcapM : cap A ξ ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
    rw [hev _ hcapM, mem_cap] at hz
    exact hz.1
  · intro hz
    have hzκ := hA z hz
    have hsz := cκ.limit z hzκ
    have hcapM : cap A (succ z) ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hsz) (fun _ h => (mem_cap.mp h).2)
    refine ⟨succ z, hsz, ?_⟩
    rw [hev _ hcapM, mem_cap]
    exact ⟨hz, self_mem_succ z⟩

theorem liftFun_iterGraph_succ {κ q A : V} (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (_hA : A ⊆ κ) (r : Nat) :
    liftFun κ (iterGraph (vRank κ) q (r + 1)) A =
      liftFun κ q (liftFun κ (iterGraph (vRank κ) q r) A) := by
  let qr := iterGraph (vRank κ) q r
  let qr1 := iterGraph (vRank κ) q (r + 1)
  have eqr : Elementary (vRank κ) qr := eq.iterGraph_elementary r
  have hqr_app : ∀ x, x ∈ vRank κ → app qr x = iterApp q r x := fun _ hx => app_graph (iterApp_df q r) hx
  have hqr1_app : ∀ x, x ∈ vRank κ → app qr1 x = app q (app qr x) := fun x hx => by
    dsimp only [qr1, iterGraph]
    rw [app_graph (iterApp_df q (r + 1)) hx, hqr_app x hx]; rfl
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hcl := vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit
  have hcap_in : ∀ B ξ, ξ ∈ κ → cap B ξ ∈ vRank κ := fun _ ξ hξ =>
    hcl.2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
  have hcap_lift : ∀ ξ, ξ ∈ κ → cap (liftFun κ qr A) ξ = cap (app qr (cap A ξ)) ξ := by
    intro ξ hξ
    apply ext; intro z
    rw [mem_cap, mem_cap, mem_liftFun]
    constructor
    · rintro ⟨⟨η, hη, hzη⟩, hzξ⟩
      refine ⟨?_, hzξ⟩
      have hξM := ord_mem_vRank cκ.ord hξ
      let ζ := bin η ξ
      have hζκ : ζ ∈ κ := by
        dsimp only [ζ]
        rcases (cκ.ord.mem hη).trichotomy (cκ.ord.mem hξ) with h | hη_eq | h
        · have : bin η ξ = ξ := ext fun w => by
            rw [mem_bin]; exact ⟨fun hw => hw.elim (fun h' => (cκ.ord.mem hξ).mem_trans h h') id, Or.inr⟩
          rw [this]; exact hξ
        · rw [hη_eq]
          have : bin ξ ξ = ξ := ext fun w => by rw [mem_bin, or_self]
          rw [this]; exact hξ
        · have : bin η ξ = η := ext fun w => by
            rw [mem_bin]; exact ⟨fun hw => hw.elim id (fun h' => (cκ.ord.mem hη).mem_trans h h'), Or.inl⟩
          rw [this]; exact hη
      have hsub1 : cap A η ⊆ cap A ζ := fun w hw =>
        mem_cap.mpr ⟨(mem_cap.mp hw).1, mem_bin.mpr (.inl (mem_cap.mp hw).2)⟩
      have hzζ : z ∈ app qr (cap A ζ) :=
        (eqr.toElemEmb.sub_iff hM.trans hM.trans (hcap_in A η hη) (hcap_in A ζ hζκ)).mp hsub1 z hzη
      have hz_qξ : z ∈ app qr ξ := by
        rcases ((eqr.vRank_props cκ).1 ξ hξ).2 with heq | hgt
        · exact heq ▸ hzξ
        · exact (cκ.ord.mem ((eqr.vRank_props cκ).1 ξ hξ).1).mem_trans hgt hzξ
      have hcap_eq : cap (cap A ζ) ξ = cap A ξ := by
        apply ext; intro w; rw [mem_cap, mem_cap, mem_cap]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, mem_bin.mpr (.inr h2)⟩, h2⟩⟩
      have h1 : z ∈ cap (app qr (cap A ζ)) (app qr ξ) := mem_cap.mpr ⟨hzζ, hz_qξ⟩
      rw [← elemEmb_isV_cap hM hM eqr.toElemEmb (hcap_in A ζ hζκ) hξM (hcap_eq ▸ hcap_in A ξ hξ), hcap_eq] at h1
      exact h1
    · rintro ⟨hz, hzξ⟩
      exact ⟨⟨ξ, hξ, hz⟩, hzξ⟩
  apply ext; intro z
  rw [mem_liftFun, mem_liftFun]
  constructor
  · rintro ⟨ξ, hξ, hz⟩
    rw [hqr1_app _ (hcap_in A ξ hξ)] at hz
    have hz_in_κ : z ∈ κ := by
      have hsub : cap A ξ ⊆ ξ := fun _ h => (mem_cap.mp h).2
      have h1 := (eqr.toElemEmb.sub_iff hM.trans hM.trans (hcap_in A ξ hξ) (ord_mem_vRank cκ.ord hξ)).mp hsub
      have h2 := (eq.toElemEmb.sub_iff hM.trans hM.trans (eqr.1.app (hcap_in A ξ hξ)) (eqr.1.app (ord_mem_vRank cκ.ord hξ))).mp h1
      exact cκ.ord.mem_trans ((eq.vRank_props cκ).1 _ ((eqr.vRank_props cκ).1 ξ hξ).1).1 (h2 z hz)
    let η := bin ξ (succ z)
    have hηκ : η ∈ κ := by
      dsimp only [η]
      have hsz := cκ.limit z hz_in_κ
      rcases (cκ.ord.mem hξ).trichotomy (cκ.ord.mem hsz) with h | hξ_eq | h
      · have : bin ξ (succ z) = succ z := ext fun w => by
          rw [mem_bin]; exact ⟨fun hw => hw.elim (fun h' => (cκ.ord.mem hsz).mem_trans h h') id, Or.inr⟩
        rw [this]; exact hsz
      · rw [hξ_eq]
        have : bin (succ z) (succ z) = succ z := ext fun w => by rw [mem_bin, or_self]
        rw [this]; exact hsz
      · have : bin ξ (succ z) = ξ := ext fun w => by
          rw [mem_bin]; exact ⟨fun hw => hw.elim id (fun h' => (cκ.ord.mem hξ).mem_trans h h'), Or.inl⟩
        rw [this]; exact hξ
    refine ⟨η, hηκ, ?_⟩
    rw [hcap_lift η hηκ, elemEmb_isV_cap hM hM eq.toElemEmb (eqr.1.app (hcap_in A η hηκ))
      (ord_mem_vRank cκ.ord hηκ) (hcap_in _ η hηκ), mem_cap]
    constructor
    · have hsub1 : cap A ξ ⊆ cap A η := fun w hw =>
        mem_cap.mpr ⟨(mem_cap.mp hw).1, mem_bin.mpr (.inl (mem_cap.mp hw).2)⟩
      have hsub2 := (eqr.toElemEmb.sub_iff hM.trans hM.trans (hcap_in A ξ hξ) (hcap_in A η hηκ)).mp hsub1
      exact (eq.toElemEmb.sub_iff hM.trans hM.trans (eqr.1.app (hcap_in A ξ hξ)) (eqr.1.app (hcap_in A η hηκ))).mp hsub2 z hz
    · have hzη : z ∈ η := mem_bin.mpr (.inr (self_mem_succ z))
      rcases ((eq.vRank_props cκ).1 η hηκ).2 with heq | hgt
      · exact heq ▸ hzη
      · exact (cκ.ord.mem ((eq.vRank_props cκ).1 η hηκ).1).mem_trans hgt hzη
  · rintro ⟨ξ, hξ, hz⟩
    rw [hcap_lift ξ hξ, elemEmb_isV_cap hM hM eq.toElemEmb (eqr.1.app (hcap_in A ξ hξ))
      (ord_mem_vRank cκ.ord hξ) (hcap_in _ ξ hξ), mem_cap] at hz
    refine ⟨ξ, hξ, ?_⟩
    rw [hqr1_app _ (hcap_in A ξ hξ)]
    exact hz.1

/-- Core Lean 4 function iteration (no Mathlib dependency). -/
def fnIter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (fnIter f n x)

theorem fnIter_add {α : Type} (f : α → α) (u v : Nat) (x : α) :
    fnIter f (u + v) x = fnIter f u (fnIter f v x) := by
  induction u with
  | zero => simp [fnIter]
  | succ u ih => rw [Nat.succ_add]; exact congrArg f ih

/-- Core Lean 4 pigeonhole on `Fin m`: every sequence `Nat → Fin m` repeats within `0..m`. -/
theorem fin_pigeonhole : ∀ (m : Nat) (f : Nat → Fin m), ∃ a b : Nat, a < b ∧ b ≤ m ∧ f a = f b := by
  intro m
  induction m with
  | zero => intro f; exact (f 0).elim0
  | succ m ih =>
    intro f
    by_cases hhit : ∃ k : Nat, k ≤ m + 1 ∧ (f k).val = m
    · obtain ⟨k, hkle, hkf⟩ := hhit
      by_cases hhit2 : ∃ j : Nat, j ≤ m + 1 ∧ j ≠ k ∧ (f j).val = m
      · obtain ⟨j, hjle, hne, hjf⟩ := hhit2
        have hfeq : f j = f k := Fin.ext (hjf.trans hkf.symm)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨j, k, hlt, hkle, hfeq⟩
        · exact ⟨k, j, hgt, hjle, hfeq.symm⟩
      · let skip : Nat → Nat := fun i => if i < k then i else i + 1
        have hskip_ne : ∀ i, i ≤ m → skip i ≠ k := fun i _ => by
          dsimp only [skip]; split <;> omega
        have hskip_le : ∀ i, i ≤ m → skip i ≤ m + 1 := fun i hi => by
          dsimp only [skip]; split <;> omega
        have hskip_lt : ∀ a b, a < b → skip a < skip b := fun a b hab => by
          dsimp only [skip]; split <;> split <;> omega
        let g : Nat → Fin m := fun i =>
          if h : (f (skip i)).val < m then ⟨(f (skip i)).val, h⟩ else ⟨0, by
            by_cases hm0 : m = 0
            · subst hm0
              have h0 : skip 0 ≤ 1 := hskip_le 0 (Nat.le_refl 0)
              have hne0 : skip 0 ≠ k := hskip_ne 0 (Nat.le_refl 0)
              have hval0 : (f (skip 0)).val = 0 := by have := (f (skip 0)).isLt; omega
              exact (hhit2 ⟨skip 0, h0, hne0, hval0⟩).elim
            · omega⟩
        obtain ⟨a, b, hab, hble, hgab⟩ := ih g
        have hfa_lt : (f (skip a)).val < m := by
          have h1 := (f (skip a)).isLt
          have h2 : (f (skip a)).val ≠ m := fun heq => hhit2 ⟨skip a, hskip_le a (by omega), hskip_ne a (by omega), heq⟩
          omega
        have hfb_lt : (f (skip b)).val < m := by
          have h1 := (f (skip b)).isLt
          have h2 : (f (skip b)).val ≠ m := fun heq => hhit2 ⟨skip b, hskip_le b hble, hskip_ne b hble, heq⟩
          omega
        have hga : (g a).val = (f (skip a)).val := by dsimp only [g]; rw [dif_pos hfa_lt]
        have hgb : (g b).val = (f (skip b)).val := by dsimp only [g]; rw [dif_pos hfb_lt]
        exact ⟨skip a, skip b, hskip_lt a b hab, hskip_le b hble, Fin.ext (hga.symm.trans ((congrArg Fin.val hgab).trans hgb))⟩
    · let g : Nat → Fin m := fun i =>
        if h : (f i).val < m then ⟨(f i).val, h⟩ else ⟨0, by
          by_cases hm0 : m = 0
          · subst hm0
            have hval0 : (f 0).val = 0 := by have := (f 0).isLt; omega
            exact (hhit ⟨0, Nat.zero_le 1, hval0⟩).elim
          · omega⟩
      obtain ⟨a, b, hab, hble, hgab⟩ := ih g
      have hfa_lt : (f a).val < m := by
        have h1 := (f a).isLt
        have h2 : (f a).val ≠ m := fun heq => hhit ⟨a, by omega, heq⟩
        omega
      have hfb_lt : (f b).val < m := by
        have h1 := (f b).isLt
        have h2 : (f b).val ≠ m := fun heq => hhit ⟨b, by omega, heq⟩
        omega
      have hga : (g a).val = (f a).val := by dsimp only [g]; rw [dif_pos hfa_lt]
      have hgb : (g b).val = (f b).val := by dsimp only [g]; rw [dif_pos hfb_lt]
      exact ⟨a, b, hab, by omega, Fin.ext (hga.symm.trans ((congrArg Fin.val hgab).trans hgb))⟩

/-- Every injective endofunction `σ : Fin m → Fin m` is pointwise periodic (`∃ r, fnIter σ (r + 1) i = i`). -/
theorem fin_inj_periodic {m : Nat} {σ : Fin m → Fin m} (hinj : ∀ x y, σ x = σ y → x = y)
    (i : Fin m) : ∃ r : Nat, fnIter σ (r + 1) i = i := by
  obtain ⟨a, b, hab, _, heq⟩ := fin_pigeonhole m (fun n => fnIter σ n i)
  have hcancel : ∀ u x y, fnIter σ u x = fnIter σ u y → x = y := by
    intro u
    induction u with
    | zero => intro _ _ h; exact h
    | succ u ih =>
      intro x y h
      exact ih x y (hinj _ _ h)
  have hb_eq : b = a + ((b - a - 1) + 1) := by omega
  rw [hb_eq, fnIter_add] at heq
  exact ⟨b - a - 1, (hcancel a i _ heq).symm⟩

/-- **HEADLINE THEOREM 2G (Exact Finite-vs-Infinite Ultrafilter Union Barrier):**
If a FINITE family `{U_0, …, U_{m-1}} ⊆ KW κ κ` is permuted by `q*` (via any injective
`σ : Fin m → Fin m`), then `movedSet q κ ∉ ⋃_{i < m} U_i`!
Contrast with Theorem 2F: an INFINITE aperiodic orbit `{k^m(s) : m < ω}` avoids finite cycles,
so `movedSet q κ ∈ ⋂_{m < ω} ⋃_{n ∈ ω} k^m(s)(n)` suffers ZERO diagonal contradiction! -/
theorem finite_perm_ultra_union_rejects_movedSet {κ q : V} (cκ : ClosedRank κ)
    (eq : Elementary (vRank κ) q) {m : Nat} (U : Fin m → V) (σ : Fin m → Fin m)
    (hU : ∀ i, U i ∈ KW κ κ)
    (hσ_inj : ∀ i j, σ i = σ j → i = j)
    (hperm : ∀ i A, A ∈ pow κ → (A ∈ U i ↔ liftFun κ q A ∈ U (σ i))) :
    ∀ i : Fin m, movedSet q κ ∉ U i := by
  intro i
  obtain ⟨r, hper⟩ := fin_inj_periodic hσ_inj i
  have hlift_k : ∀ k : Nat, ∀ A, A ∈ pow κ →
      (A ∈ U i ↔ liftFun κ (iterGraph (vRank κ) q k) A ∈ U (fnIter σ k i)) := by
    intro k
    induction k with
    | zero =>
      intro A hAp
      rw [liftFun_iterGraph_zero cκ (mem_pow.mp hAp)]
      rfl
    | succ k ih =>
      intro A hAp
      rw [liftFun_iterGraph_succ cκ eq (mem_pow.mp hAp) k]
      have hB_pow : liftFun κ (iterGraph (vRank κ) q k) A ∈ pow κ :=
        mem_pow.mpr (liftFun_sub cκ (eq.iterGraph_elementary k) (mem_pow.mp hAp))
      exact (ih A hAp).trans (hperm (fnIter σ k i) _ hB_pow)
  have hpres_r : ∀ A, A ∈ pow κ → (A ∈ U i ↔ liftFun κ (iterGraph (vRank κ) q (r + 1)) A ∈ U i) := by
    intro A hAp
    have h1 := hlift_k (r + 1) A hAp
    rwa [hper] at h1
  have hnot := Pass_of_lift_preserves cκ (eq.iterGraph_elementary (r + 1)) (hU i) hpres_r
  rwa [movedSet_iterGraph_eq cκ eq r] at hnot

/-! ## Section 6: Explicit Non-Vacuity & Non-Degeneracy Audit for Wave 9-A -/

/-- Comprehensive non-vacuity and non-degeneracy audit for all Wave 9-A definitions:
1. `gDef X` is genuine Gödel definability (every meta-level formula with parameters in `X` defines a set in `gDef X`).
2. `lOmega (singPinHull δ p)` and `vOmega (singPinHull δ p)` are transitive, contain `δ`, and admit `Elementary id`.
3. For every `LimOrd α`, `vLevel α (cumPinHull α δ p)` is transitive, contains `δ`, is closed under `pow`, and admits `Elementary id`.
4. For every `LimOrd α`, every transitive `A ∋ omega V`, and every `Elementary (vLevel α A) q` with
   `CriticalAt q c` (`c ∈ vLevel α A`), `c` is a genuine uncountable limit cardinal (`omega V ∈ c`, limit, `Cardinal c`). -/
theorem nonvacuity_and_nondegeneracy_audit_9A (δ p : V) :
    (∀ (X : V) (m : Nat) (φ : Formula (Option (Fin m))) (v : Fin m → V),
      (∀ i, v i ∈ X) → sep X (fun z => φ.sat X (extendEnv v z)) ∈ gDef X) ∧
    (TransSet (lOmega (singPinHull δ p)) ∧ δ ∈ lOmega (singPinHull δ p) ∧
      Elementary (lOmega (singPinHull δ p)) (graph (lOmega (singPinHull δ p)) (fun x => x))) ∧
    (TransSet (vOmega (singPinHull δ p)) ∧ δ ∈ vOmega (singPinHull δ p) ∧
      Elementary (vOmega (singPinHull δ p)) (graph (vOmega (singPinHull δ p)) (fun x => x))) ∧
    (∀ (α : V), LimOrd α →
      TransSet (vLevel α (cumPinHull α δ p)) ∧ δ ∈ vLevel α (cumPinHull α δ p) ∧
      (∀ x, x ∈ vLevel α (cumPinHull α δ p) → pow x ∈ vLevel α (cumPinHull α δ p)) ∧
      Elementary (vLevel α (cumPinHull α δ p)) (graph (vLevel α (cumPinHull α δ p)) (fun x => x))) ∧
    (∀ (α A q c : V), LimOrd α → TransSet A → omega V ∈ A →
      Elementary (vLevel α A) q → CriticalAt q c → c ∈ vLevel α A →
      omega V ∈ c ∧ (∀ x, x ∈ c → succ x ∈ c) ∧ Cardinal c) := by
  refine ⟨fun X _ φ v hv => gDef_meta_formula_sep X φ v hv, ?_, ?_, ?_, ?_⟩
  · exact ⟨cumOmega_trans cumOmegaStep_gDef (singPinHull_trans δ p),
      sub_cumOmega cumOmegaStep_gDef _ _ (mem_singPinHull_iff.mpr (.inl (singBase_parts δ p).1)),
      Elementary.id_self _⟩
  · exact ⟨cumOmega_trans cumOmegaStep_pow (singPinHull_trans δ p),
      sub_cumOmega cumOmegaStep_pow _ _ (mem_singPinHull_iff.mpr (.inl (singBase_parts δ p).1)),
      Elementary.id_self _⟩
  · intro α hα
    have hA := cumPinHull_trans α δ p
    refine ⟨vLevel_trans hA hα.1,
      (mem_vLevel_limit_iff hA hα).mpr ⟨∅, hα.2.1, by
        rw [vLevel_zero]; exact mem_cumPinHull_iff.mpr (.inl (singBase_parts δ p).1)⟩,
      fun x hx => ?_, Elementary.id_self _⟩
    obtain ⟨β, hβα, hxβ⟩ := (mem_vLevel_limit_iff hA hα).mp hx
    refine (mem_vLevel_limit_iff hA hα).mpr ⟨succ (succ β), hα.2.2 _ (hα.2.2 β hβα), ?_⟩
    rw [vLevel_succ hA (hα.1.mem hβα).succ, mem_pow]
    intro y hy
    rw [vLevel_succ hA (hα.1.mem hβα), mem_pow]
    exact fun z hz => vLevel_trans hA (hα.1.mem hβα) x hxβ z (mem_pow.mp hy z hz)
  · intro α A q c hα hA hωA eq cqc hcM
    have hM := vLevel_trans hA hα.1
    have hωM : omega V ∈ vLevel α A :=
      (mem_vLevel_limit_iff hA hα).mpr ⟨∅, hα.2.1, by rw [vLevel_zero]; exact hωA⟩
    refine ⟨eq.crit_gt_omega hM hωM cqc hcM, eq.crit_is_limit hM hωM cqc hcM, ?_⟩
    refine eq.crit_is_cardinal hM cqc hcM fun a ha g hg => ?_
    obtain ⟨β, hβα, hcβ⟩ := (mem_vLevel_limit_iff hA hα).mp hcM
    have oβ := hα.1.mem hβα
    have hsub_c : c ⊆ vLevel β A := vLevel_trans hA oβ c hcβ
    have hsub_a : a ⊆ vLevel β A := vLevel_trans hA oβ a (hsub_c a ha)
    refine (mem_vLevel_limit_iff hA hα).mpr
      ⟨succ (succ (succ β)), hα.2.2 _ (hα.2.2 _ (hα.2.2 β hβα)), ?_⟩
    rw [vLevel_succ hA oβ.succ.succ, mem_pow]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hg.1.mem.mp hz
    have hxβ : x ∈ vLevel β A := hsub_a x hx
    have hyβ : app g x ∈ vLevel β A := hsub_c _ (hg.1.app hx)
    have h1 : up x x ∈ vLevel (succ β) A := by
      rw [vLevel_succ hA oβ, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact hxβ
    have h2 : up x (app g x) ∈ vLevel (succ β) A := by
      rw [vLevel_succ hA oβ, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> assumption
    rw [vLevel_succ hA oβ.succ, mem_pow]
    intro w hw; rcases mem_up.mp hw with rfl | rfl <;> assumption

end
end Bk

