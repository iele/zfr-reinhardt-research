import VHierarchy
import Compilation

/-!
# Parameter-free internal definability (`MT` / `MP`), ordinal addition, and `[Ord]^ω`-proto Rank-Berkeley

Defines `MT M` / `MP M` (first-order terms and predicates definable over a set `M`
with zero external parameters), compiles them to `Bk.Formula`, proves automatic
preservation under `Elementary M j`, and develops ordinal addition `ordAdd` and
the `[Ord]^ω`-proto Rank-Berkeley property.
-/

set_option autoImplicit false
open Lean Meta Elab Tactic

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Parameter-free definability over a set `M` (`MT` / `MP`) -/

def InM (M : V) {Γ : Ctx V} (i : Γ.I) : Prop :=
  ∀ x, Γ.var x → x i ∈ M

theorem InM.nil (M : V) (i : (Ctx.nil V).I) : InM M (Γ := Ctx.nil V) i :=
  fun _ h => False.elim h

theorem InM.more {M : V} {Γ : Ctx V} {i : Γ.I} {y : V}
    (hi : InM M (Γ := Γ) i) (hy : y ∈ M) : InM M (Γ := Γ.more) (i, y) := by
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact hy
  · exact hi x hx

mutual
inductive MT (M : V) : (Γ : Ctx V) → (Γ.I → V) → Prop
| var {Γ : Ctx V} {x} : Γ.var x → MT M Γ x
| unique {Γ : Ctx V} {f} {p : Γ.I → V → Prop} :
    MP M Γ.more (fun i => p i.1 i.2) →
    (∀ i, InM M (Γ := Γ) i → f i ∈ M ∧ ∀ y, y ∈ M → (p i y ↔ y = f i)) →
    MT M Γ f
| congr {Γ : Ctx V} {f g : Γ.I → V} :
    MT M Γ f → (∀ i, InM M (Γ := Γ) i → f i = g i) → MT M Γ g

inductive MP (M : V) : (Γ : Ctx V) → (Γ.I → Prop) → Prop
| mem {Γ : Ctx V} {x y} : MT M Γ x → MT M Γ y → MP M Γ (fun i => x i ∈ y i)
| eq {Γ : Ctx V} {x y} : MT M Γ x → MT M Γ y → MP M Γ (fun i => x i = y i)
| neg {Γ : Ctx V} {p} : MP M Γ p → MP M Γ (fun i => ¬ p i)
| and {Γ : Ctx V} {p q} : MP M Γ p → MP M Γ q → MP M Γ (fun i => p i ∧ q i)
| or {Γ : Ctx V} {p q} : MP M Γ p → MP M Γ q → MP M Γ (fun i => p i ∨ q i)
| imp {Γ : Ctx V} {p q} : MP M Γ p → MP M Γ q → MP M Γ (fun i => p i → q i)
| iff {Γ : Ctx V} {p q} : MP M Γ p → MP M Γ q → MP M Γ (fun i => p i ↔ q i)
| all {Γ : Ctx V} {p : Γ.I → V → Prop} :
    MP M Γ.more (fun i => p i.1 i.2) → MP M Γ (fun i => ∀ x, x ∈ M → p i x)
| ex {Γ : Ctx V} {p : Γ.I → V → Prop} :
    MP M Γ.more (fun i => p i.1 i.2) → MP M Γ (fun i => ∃ x, x ∈ M ∧ p i x)
| congr {Γ : Ctx V} {p q : Γ.I → Prop} :
    MP M Γ p → (∀ i, InM M (Γ := Γ) i → (p i ↔ q i)) → MP M Γ q
end

def MP1 (M : V) (p : V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x}, MT M Γ x → MP M Γ (fun i => p (x i))
def MP2 (M : V) (p : V → V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x y}, MT M Γ x → MT M Γ y → MP M Γ (fun i => p (x i) (y i))
def MP3 (M : V) (p : V → V → V → Prop) : Prop :=
  ∀ {Γ : Ctx V} {x y z}, MT M Γ x → MT M Γ y → MT M Γ z →
    MP M Γ (fun i => p (x i) (y i) (z i))
def MT0 (M : V) (c : V) : Prop :=
  ∀ {Γ : Ctx V}, MT M Γ (fun _ => c)
def MT1 (M : V) (f : V → V) : Prop :=
  ∀ {Γ : Ctx V} {x}, MT M Γ x → MT M Γ (fun i => f (x i))
def MT2 (M : V) (f : V → V → V) : Prop :=
  ∀ {Γ : Ctx V} {x y}, MT M Γ x → MT M Γ y → MT M Γ (fun i => f (x i) (y i))
def MT3 (M : V) (f : V → V → V → V) : Prop :=
  ∀ {Γ : Ctx V} {x y z}, MT M Γ x → MT M Γ y → MT M Γ z →
    MT M Γ (fun i => f (x i) (y i) (z i))

section WeakeningM
variable {M : V} {Γ Δ : Ctx V} {x y : Γ.I → V} {p q : Γ.I → Prop}

theorem InM.weaken {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) {i : Δ.I}
    (hi : InM M (Γ := Δ) i) : InM M (Γ := Γ) (f i) :=
  fun x hx => hi (fun j => x (f j)) (hf x hx)

mutual
theorem MT.move {Γ : Ctx V} {x : Γ.I → V} (hx : MT M Γ x)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    MT M Δ (fun i => x (f i)) :=
  match hx with
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun i hi => e (f i) (hi.weaken hf))
  | .congr h e => .congr (h.move hf) (fun i hi => e (f i) (hi.weaken hf))

theorem MP.move {Γ : Ctx V} {p : Γ.I → Prop} (hp : MP M Γ p)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    MP M Δ (fun i => p (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .ex a => .ex (a.move hf.more)
  | .all a => .all (a.move hf.more)
  | .congr a e => .congr (a.move hf) (fun i hi => e (f i) (hi.weaken hf))
end

theorem MT.last : MT M Γ.more (fun i => i.2) := .var (.inl rfl)
theorem MT.old (h : MT M Γ x) : MT M Γ.more (fun i => x i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x, hx, rfl⟩
theorem MP.old (h : MP M Γ p) : MP M Γ.more (fun i => p i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun x hx => .inr ⟨x, hx, rfl⟩

theorem MT.inM {Γ : Ctx V} {x : Γ.I → V} (hx : MT M Γ x) {i : Γ.I}
    (hi : InM M (Γ := Γ) i) : x i ∈ M :=
  match hx with
  | .var h => hi _ h
  | .unique _ e => (e i hi).1
  | .congr h e => e i hi ▸ h.inM hi

theorem MP.ball {Γ : Ctx V} {a : Γ.I → V} {p : Γ.I → V → Prop}
    (hM : TransSet M) (da : MT M Γ a) (dp : MP M Γ.more (fun i => p i.1 i.2)) :
    MP M Γ (fun i => ∀ x, x ∈ a i → p i x) :=
  MP.congr (MP.all (p := fun i x => x ∈ a i → p i x) (.imp (.mem .last da.old) dp)) (fun _ hi =>
    ⟨fun h x hx => h x (hM _ (da.inM hi) x hx) hx, fun h x _ hx => h x hx⟩)

theorem MP.bex {Γ : Ctx V} {a : Γ.I → V} {p : Γ.I → V → Prop}
    (hM : TransSet M) (da : MT M Γ a) (dp : MP M Γ.more (fun i => p i.1 i.2)) :
    MP M Γ (fun i => ∃ x, x ∈ a i ∧ p i x) :=
  MP.congr (MP.ex (p := fun i x => x ∈ a i ∧ p i x) (.and (.mem .last da.old) dp)) (fun _ hi =>
    ⟨fun ⟨x, _, hxa, hp⟩ => ⟨x, hxa, hp⟩, fun ⟨x, hxa, hp⟩ => ⟨x, hM _ (da.inM hi) x hxa, hxa, hp⟩⟩)

theorem MT.sub {Γ : Ctx V} {a b : Γ.I → V} (hM : TransSet M)
    (da : MT M Γ a) (db : MT M Γ b) : MP M Γ (fun i => a i ⊆ b i) :=
  MP.ball hM da (.mem .last db.old)

theorem MT.ne {Γ : Ctx V} {a b : Γ.I → V} (da : MT M Γ a) (db : MT M Γ b) :
    MP M Γ (fun i => a i ≠ b i) :=
  .neg (.eq da db)

theorem MT.notMem {Γ : Ctx V} {a b : Γ.I → V} (da : MT M Γ a) (db : MT M Γ b) :
    MP M Γ (fun i => a i ∉ b i) :=
  .neg (.mem da db)

end WeakeningM

/-! ## 2. Compilation of `MT` / `MP` to `Bk.Formula` and `Elementary` preservation -/

structure NamesM {Γ : Ctx V} {α : Type} (v : Γ.I → α → V) : Prop where
  variableAt : ∀ x, Γ.var x → ∃ a, ∀ i, v i a = x i

omit [ZF V] in
theorem NamesM.more {Γ : Ctx V} {α : Type} {v : Γ.I → α → V}
    (h : NamesM (Γ := Γ) v) :
    NamesM (Γ := Γ.more) (fun i => extendEnv (v i.1) i.2) := by
  constructor
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact ⟨none, fun _ => rfl⟩
  · obtain ⟨a, ha⟩ := h.variableAt x hx
    exact ⟨some a, fun i => ha i.1⟩

theorem namesM_nil (V : Type) :
    NamesM (Γ := Ctx.nil V) (fun (_ : Unit) => (Empty.elim : Empty → V)) :=
  ⟨fun _ h => False.elim h⟩

theorem Formula.sat_ex {M : V} {α : Type} {v : α → V} {φ : Formula (Option α)} :
    φ.ex.sat M v ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv v x) := by
  simp only [Formula.ex, Formula.sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro x hx hsat
    exact hne ⟨x, hx, hsat⟩
  · rintro ⟨x, hx, hsat⟩ hall
    exact hall x hx hsat

theorem Formula.sat_ren {M : V} {α β : Type} (φ : Formula α)
    {v : α → V} {w : β → V} (f : α → β) (e : ∀ i, w (f i) = v i) :
    (φ.ren f).sat M w ↔ φ.sat M v := by
  induction φ generalizing β with
  | eq i j => simp only [Formula.ren, Formula.sat, e]
  | mem i j => simp only [Formula.ren, Formula.sat, e]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik => exact and_congr (ih _ e) (ik _ e)
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply ih
    intro i
    cases i with
    | none => rfl
    | some i => exact e i

theorem Formula.sat_compare {M : V} {α : Type} (φ ψ : Formula (Option α))
    (opF : Formula (Option (Option α))) (v : α → V) :
    (Formula.compare φ ψ opF).sat M v ↔
      ∃ x, x ∈ M ∧ ∃ y, y ∈ M ∧ φ.sat M (extendEnv v x) ∧
        ψ.sat M (extendEnv v y) ∧ opF.sat M (extendEnv (extendEnv v x) y) := by
  simp only [Formula.compare, Formula.sat_ex, Formula.sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact and_congr (Formula.sat_ren _ _ (fun _ => rfl))
    (and_congr (Formula.sat_ren _ _ (by intro i; cases i <;> rfl)) Iff.rfl)

mutual
theorem MT.compile {M : V} {Γ : Ctx V} {x : Γ.I → V} (d : MT M Γ x)
    {α : Type} {v : Γ.I → α → V} (h : NamesM (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ i, InM M (Γ := Γ) i →
      x i ∈ M ∧ ∀ y, y ∈ M → (φ.sat M (extendEnv (v i) y) ↔ y = x i) :=
  match d with
  | .var hx => by
    obtain ⟨a, ha⟩ := h.variableAt _ hx
    exact ⟨.eq none (some a), fun i hi =>
      ⟨hi _ hx, fun y _ => by simp [Formula.sat, extendEnv, ha]⟩⟩
  | .unique hp u => by
    obtain ⟨φ, hφ⟩ := hp.compile h.more
    exact ⟨φ, fun i hi =>
      ⟨(u i hi).1, fun y hy => (hφ (i, y) (hi.more hy)).trans ((u i hi).2 y hy)⟩⟩
  | .congr hx e => by
    obtain ⟨φ, hφ⟩ := hx.compile h
    exact ⟨φ, fun i hi => by
      obtain ⟨hxM, hspec⟩ := hφ i hi
      rw [← e i hi]
      exact ⟨hxM, hspec⟩⟩

theorem MP.compile {M : V} {Γ : Ctx V} {p : Γ.I → Prop} (d : MP M Γ p)
    {α : Type} {v : Γ.I → α → V} (h : NamesM (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ i, InM M (Γ := Γ) i → (φ.sat M (v i) ↔ p i) :=
  match d with
  | .mem (x := x) (y := y) hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    refine ⟨Formula.compare a b (.mem (some none) none), fun i hi => ?_⟩
    rw [Formula.sat_compare]
    obtain ⟨hxM, ha'⟩ := ha i hi
    obtain ⟨hyM, hb'⟩ := hb i hi
    constructor
    · rintro ⟨u, huM, w, hwM, hua, hwb, hmem⟩
      rw [ha' u huM] at hua
      rw [hb' w hwM] at hwb
      subst hua; subst hwb
      exact hmem
    · intro hmem
      exact ⟨x i, hxM, y i, hyM, (ha' _ hxM).mpr rfl, (hb' _ hyM).mpr rfl, hmem⟩
  | .eq (x := x) (y := y) hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    refine ⟨Formula.compare a b (.eq (some none) none), fun i hi => ?_⟩
    rw [Formula.sat_compare]
    obtain ⟨hxM, ha'⟩ := ha i hi
    obtain ⟨hyM, hb'⟩ := hb i hi
    constructor
    · rintro ⟨u, huM, w, hwM, hua, hwb, heq⟩
      rw [ha' u huM] at hua
      rw [hb' w hwM] at hwb
      subst hua; subst hwb
      exact heq
    · intro heq
      exact ⟨x i, hxM, y i, hyM, (ha' _ hxM).mpr rfl, (hb' _ hyM).mpr rfl, heq⟩
  | .neg hx => by
    obtain ⟨a, ha⟩ := hx.compile h
    exact ⟨a.neg, fun i hi => not_congr (ha i hi)⟩
  | .and hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.and b, fun i hi => and_congr (ha i hi) (hb i hi)⟩
  | .or hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.or b, fun i hi => Formula.sat_or.trans (or_congr (ha i hi) (hb i hi))⟩
  | .imp hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.imp b, fun i hi => Formula.sat_imp.trans (imp_congr (ha i hi) (hb i hi))⟩
  | .iff hx hy => by
    obtain ⟨a, ha⟩ := hx.compile h
    obtain ⟨b, hb⟩ := hy.compile h
    exact ⟨a.equiv b, fun i hi => Formula.sat_equiv.trans (iff_congr (ha i hi) (hb i hi))⟩
  | .all hx => by
    obtain ⟨a, ha⟩ := hx.compile h.more
    exact ⟨a.all, fun i hi => forall_congr' fun x => imp_congr_right fun hxM => ha (i, x) (hi.more hxM)⟩
  | .ex hx => by
    obtain ⟨a, ha⟩ := hx.compile h.more
    exact ⟨a.ex, fun i hi => Formula.sat_ex.trans (exists_congr fun x =>
      and_congr_right fun hxM => ha (i, x) (hi.more hxM))⟩
  | .congr hp e => by
    obtain ⟨a, ha⟩ := hp.compile h
    exact ⟨a, fun i hi => (ha i hi).trans (e i hi)⟩
end

theorem Elementary.preserves_MT0 {M j c : V} (e : Elementary M j) (dc : MT0 M c) :
    app j c = c := by
  obtain ⟨φ, hφ⟩ := (dc (Γ := Ctx.nil V)).compile (namesM_nil V)
  obtain ⟨hcM, hspec⟩ := hφ () (InM.nil M ())
  have h1 : φ.sat M (extendEnv Empty.elim c) := (hspec c hcM).mpr rfl
  have h2 : φ.sat M (fun a => app j (extendEnv Empty.elim c a)) :=
    (e.2 φ (extendEnv Empty.elim c) (fun | none => hcM | some a => a.elim)).mp h1
  have heq : (fun a => app j (extendEnv Empty.elim c a)) = extendEnv Empty.elim (app j c) := by
    funext a; cases a with | none => rfl | some a => exact a.elim
  rw [heq] at h2
  exact (hspec (app j c) (e.1.app hcM)).mp h2

theorem Elementary.preserves_MT1 {M j : V} {f : V → V} (e : Elementary M j) (df : MT1 M f)
    {x : V} (hx : x ∈ M) : app j (f x) = f (app j x) := by
  obtain ⟨φ, hφ⟩ := (df (Γ := (Ctx.nil V).more) MT.last).compile (namesM_nil V).more
  obtain ⟨hfxM, hspec1⟩ := hφ ((), x) ((InM.nil M ()).more hx)
  obtain ⟨_, hspec2⟩ := hφ ((), app j x) ((InM.nil M ()).more (e.1.app hx))
  let v := extendEnv (extendEnv (Empty.elim : Empty → V) x) (f x)
  have hv : ∀ a, v a ∈ M := fun | none => hfxM | some none => hx | some (some a) => a.elim
  have h1 : φ.sat M v := (hspec1 (f x) hfxM).mpr rfl
  have h2 := (e.2 φ v hv).mp h1
  have heq : (fun a => app j (v a)) =
      extendEnv (extendEnv (Empty.elim : Empty → V) (app j x)) (app j (f x)) := by
    funext a; cases a with | none => rfl | some b => cases b with | none => rfl | some a => exact a.elim
  rw [heq] at h2
  exact (hspec2 (app j (f x)) (e.1.app hfxM)).mp h2

theorem Elementary.preserves_MT2 {M j : V} {f : V → V → V} (e : Elementary M j) (df : MT2 M f)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j (f x y) = f (app j x) (app j y) := by
  obtain ⟨φ, hφ⟩ := (df (Γ := (Ctx.nil V).more.more) MT.last.old MT.last).compile
    (namesM_nil V).more.more
  obtain ⟨hfM, hspec1⟩ := hφ (((), x), y) (((InM.nil M ()).more hx).more hy)
  obtain ⟨_, hspec2⟩ := hφ (((), app j x), app j y)
    (((InM.nil M ()).more (e.1.app hx)).more (e.1.app hy))
  let v := extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) x) y) (f x y)
  have hv : ∀ a, v a ∈ M := fun
    | none => hfM | some none => hy | some (some none) => hx | some (some (some a)) => a.elim
  have h1 : φ.sat M v := (hspec1 (f x y) hfM).mpr rfl
  have h2 := (e.2 φ v hv).mp h1
  have heq : (fun a => app j (v a)) =
      extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) (app j x)) (app j y))
        (app j (f x y)) := by
    funext a
    cases a with
    | none => rfl
    | some b => cases b with
      | none => rfl
      | some c => cases c with | none => rfl | some a => exact a.elim
  rw [heq] at h2
  exact (hspec2 (app j (f x y)) (e.1.app hfM)).mp h2

theorem Elementary.preserves_MT3 {M j : V} {f : V → V → V → V} (e : Elementary M j)
    (df : MT3 M f) {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    app j (f x y z) = f (app j x) (app j y) (app j z) := by
  obtain ⟨φ, hφ⟩ := (df (Γ := (Ctx.nil V).more.more.more)
    MT.last.old.old MT.last.old MT.last).compile (namesM_nil V).more.more.more
  obtain ⟨hfM, hspec1⟩ := hφ ((((), x), y), z) ((((InM.nil M ()).more hx).more hy).more hz)
  obtain ⟨_, hspec2⟩ := hφ ((((), app j x), app j y), app j z)
    ((((InM.nil M ()).more (e.1.app hx)).more (e.1.app hy)).more (e.1.app hz))
  let v := extendEnv (extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) x) y) z) (f x y z)
  have hv : ∀ a, v a ∈ M := fun
    | none => hfM | some none => hz | some (some none) => hy
    | some (some (some none)) => hx | some (some (some (some a))) => a.elim
  have h1 : φ.sat M v := (hspec1 (f x y z) hfM).mpr rfl
  have h2 := (e.2 φ v hv).mp h1
  have heq : (fun a => app j (v a)) =
      extendEnv (extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) (app j x))
        (app j y)) (app j z)) (app j (f x y z)) := by
    funext a
    cases a with
    | none => rfl
    | some b => cases b with
      | none => rfl
      | some c => cases c with
        | none => rfl
        | some d => cases d with | none => rfl | some a => exact a.elim
  rw [heq] at h2
  exact (hspec2 (app j (f x y z)) (e.1.app hfM)).mp h2

theorem Elementary.preserves_MP1 {M j : V} {p : V → Prop} (e : Elementary M j) (dp : MP1 M p)
    {x : V} (hx : x ∈ M) : p x ↔ p (app j x) := by
  obtain ⟨φ, hφ⟩ := (dp (Γ := (Ctx.nil V).more) MT.last).compile (namesM_nil V).more
  have h1 := hφ ((), x) ((InM.nil M ()).more hx)
  have h2 := hφ ((), app j x) ((InM.nil M ()).more (e.1.app hx))
  let v := extendEnv (Empty.elim : Empty → V) x
  have hv : ∀ a, v a ∈ M := fun | none => hx | some a => a.elim
  have heq : (fun a => app j (v a)) = extendEnv (Empty.elim : Empty → V) (app j x) := by
    funext a; cases a with | none => rfl | some a => exact a.elim
  rw [← h1, ← h2, ← heq]
  exact e.2 φ v hv

theorem Elementary.preserves_MP2 {M j : V} {p : V → V → Prop} (e : Elementary M j) (dp : MP2 M p)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) : p x y ↔ p (app j x) (app j y) := by
  obtain ⟨φ, hφ⟩ := (dp (Γ := (Ctx.nil V).more.more) MT.last.old MT.last).compile
    (namesM_nil V).more.more
  have h1 := hφ (((), x), y) (((InM.nil M ()).more hx).more hy)
  have h2 := hφ (((), app j x), app j y) (((InM.nil M ()).more (e.1.app hx)).more (e.1.app hy))
  let v := extendEnv (extendEnv (Empty.elim : Empty → V) x) y
  have hv : ∀ a, v a ∈ M := fun | none => hy | some none => hx | some (some a) => a.elim
  have heq : (fun a => app j (v a)) =
      extendEnv (extendEnv (Empty.elim : Empty → V) (app j x)) (app j y) := by
    funext a; cases a with | none => rfl | some b => cases b with | none => rfl | some a => exact a.elim
  rw [← h1, ← h2, ← heq]
  exact e.2 φ v hv

theorem Elementary.preserves_MP3 {M j : V} {p : V → V → V → Prop} (e : Elementary M j)
    (dp : MP3 M p) {x y z : V} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    p x y z ↔ p (app j x) (app j y) (app j z) := by
  obtain ⟨φ, hφ⟩ := (dp (Γ := (Ctx.nil V).more.more.more)
    MT.last.old.old MT.last.old MT.last).compile (namesM_nil V).more.more.more
  have h1 := hφ ((((), x), y), z) ((((InM.nil M ()).more hx).more hy).more hz)
  have h2 := hφ ((((), app j x), app j y), app j z)
    ((((InM.nil M ()).more (e.1.app hx)).more (e.1.app hy)).more (e.1.app hz))
  let v := extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) x) y) z
  have hv : ∀ a, v a ∈ M := fun
    | none => hz | some none => hy | some (some none) => hx | some (some (some a)) => a.elim
  have heq : (fun a => app j (v a)) =
      extendEnv (extendEnv (extendEnv (Empty.elim : Empty → V) (app j x)) (app j y)) (app j z) := by
    funext a
    cases a with
    | none => rfl
    | some b => cases b with
      | none => rfl
      | some c => cases c with | none => rfl | some a => exact a.elim
  rw [← h1, ← h2, ← heq]
  exact e.2 φ v hv

/-! ## 3. Ordinal addition `ordAdd` and `[Ord]^ω`-proto Rank-Berkeley -/

def ordAddStep (a x g : V) : V :=
  bin a (un (repl x (fun y => succ (app g y))))

theorem ordAddStep_df {Γ : Ctx V} {a x g : Γ.I → V}
    (da : DT Γ a) (dx : DT Γ x) (dg : DT Γ g) :
    DT Γ (fun i => ordAddStep (a i) (x i) (g i)) := by
  unfold ordAddStep; definable

theorem ordAddStep_local {a θ : V} (oθ : Ord θ) :
    PredLocal θ (fun u v => u ∈ v) (ordAddStep a) := by
  intro x hx u v heq
  unfold ordAddStep
  congr 2
  apply ext
  intro z
  have d1 : T₁ (fun (y : V) => succ (app u y)) := by definable
  have d2 : T₁ (fun (y : V) => succ (app v y)) := by definable
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (app_eq_on (heq y (oθ.mem_trans hx hy) hy))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (app_eq_on (heq y (oθ.mem_trans hx hy) hy)).symm⟩

def ordAdd (a b : V) : V :=
  app (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a)) b

theorem ordAdd_df {Γ : Ctx V} {a b : Γ.I → V} (da : DT Γ a) (db : DT Γ b) :
    DT Γ (fun i => ordAdd (a i) (b i)) := by
  unfold ordAdd; definable

theorem ordAdd_rec_agree {a α β : V} (oα : Ord α) (oβ : Ord β) {γ : V}
    (hγα : γ ∈ α) (hγβ : γ ∈ β) :
    app (recGraph α (fun u v => u ∈ v) (ordAddStep a)) γ =
    app (recGraph β (fun u v => u ∈ v) (ordAddStep a)) γ := by
  have ds : T₂ (ordAddStep a) := by intro Γ x g dx dg; exact ordAddStep_df (.par a) dx dg
  refine oα.induction
    (fun u => u ∈ β →
      app (recGraph α (fun x y => x ∈ y) (ordAddStep a)) u =
      app (recGraph β (fun x y => x ∈ y) (ordAddStep a)) u)
    (by definable) ?_ γ hγα hγβ
  intro u hu ih huβ
  rw [(mem_wfOn α).rec_eq (by definable) ds (ordAddStep_local oα) hu,
      (mem_wfOn β).rec_eq (by definable) ds (ordAddStep_local oβ) huβ]
  change bin a (un (repl u (fun y => succ (app (recGraph α (fun x y => x ∈ y) (ordAddStep a)) y)))) =
    bin a (un (repl u (fun y => succ (app (recGraph β (fun x y => x ∈ y) (ordAddStep a)) y))))
  congr 2
  apply ext
  intro z
  have d1 : T₁ (fun (y : V) => succ (app (recGraph α (fun x y => x ∈ y) (ordAddStep a)) y)) := by
    definable
  have d2 : T₁ (fun (y : V) => succ (app (recGraph β (fun x y => x ∈ y) (ordAddStep a)) y)) := by
    definable
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (ih y hy (oβ.mem_trans huβ hy))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (ih y hy (oβ.mem_trans huβ hy)).symm⟩

theorem ordAdd_eq {a b : V} (ob : Ord b) :
    ordAdd a b = bin a (un (repl b (fun y => succ (ordAdd a y)))) := by
  have ds : T₂ (ordAddStep a) := by intro Γ x g dx dg; exact ordAddStep_df (.par a) dx dg
  unfold ordAdd
  rw [(mem_wfOn (succ b)).rec_eq (by definable) ds (ordAddStep_local ob.succ) (self_mem_succ b)]
  change bin a (un (repl b (fun y => succ (app (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a)) y)))) =
    bin a (un (repl b (fun y => succ (app (recGraph (succ y) (fun u v => u ∈ v) (ordAddStep a)) y))))
  congr 2
  apply ext
  intro z
  have d1 : T₁ (fun (y : V) => succ (app (recGraph (succ b) (fun u v => u ∈ v) (ordAddStep a)) y)) := by
    definable
  have d2 : T₁ (fun (y : V) => succ (app (recGraph (succ y) (fun u v => u ∈ v) (ordAddStep a)) y)) := by
    definable
  rw [mem_repl d1, mem_repl d2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (ordAdd_rec_agree ob.succ (ob.mem hy).succ
      (mem_succ.mpr (.inl hy)) (self_mem_succ y))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg succ (ordAdd_rec_agree ob.succ (ob.mem hy).succ
      (mem_succ.mpr (.inl hy)) (self_mem_succ y)).symm⟩

theorem ord_ordAdd {a b : V} (oa : Ord a) (ob : Ord b) : Ord (ordAdd a b) := by
  refine ob.succ.induction (fun y => Ord (ordAdd a y)) (by definable) ?_ b (self_mem_succ b)
  intro y hy ih
  have oy := ob.succ.mem hy
  rw [ordAdd_eq oy]
  apply ord_bin oa
  apply ord_un_of_ord_members
  intro z hz
  obtain ⟨u, hu, rfl⟩ := (mem_repl (show T₁ (fun (u : V) => succ (ordAdd a u)) by definable)).mp hz
  exact (ih u hu).succ

theorem ordAdd_zero (a : V) : ordAdd a ∅ = a := by
  rw [ordAdd_eq ord_empty]
  apply ext
  intro z
  rw [mem_bin, mem_un]
  constructor
  · rintro (h | ⟨y, hy, _⟩)
    · exact h
    · obtain ⟨u, hu, _⟩ := (mem_repl (show T₁ (fun (u : V) => succ (ordAdd a u)) by definable)).mp hy
      exact (not_mem_empty u hu).elim
  · exact Or.inl

theorem ordAdd_le_left {a b : V} (ob : Ord b) : a ⊆ ordAdd a b := by
  rw [ordAdd_eq ob]
  exact fun _ hz => mem_bin.mpr (.inl hz)

theorem ordAdd_strict_mono {a b c : V} (oc : Ord c) (hbc : b ∈ c) :
    ordAdd a b ∈ ordAdd a c := by
  rw [ordAdd_eq oc]
  refine mem_bin.mpr (.inr (mem_un.mpr ⟨succ (ordAdd a b), ?_, self_mem_succ _⟩))
  exact (mem_repl (show T₁ (fun (u : V) => succ (ordAdd a u)) by definable)).mpr ⟨b, hbc, rfl⟩

theorem ordAdd_succ {a b : V} (oa : Ord a) (ob : Ord b) :
    ordAdd a (succ b) = succ (ordAdd a b) := by
  apply ext
  intro z
  rw [ordAdd_eq ob.succ, mem_bin, mem_un, mem_succ]
  have d : T₁ (fun (u : V) => succ (ordAdd a u)) := by definable
  constructor
  · rintro (hza | ⟨y, hy, hzy⟩)
    · exact .inl (ordAdd_le_left ob z hza)
    · obtain ⟨u, hu, rfl⟩ := (mem_repl d).mp hy
      rcases mem_succ.mp hu with hlt | rfl
      · have hsub : succ (ordAdd a u) ⊆ ordAdd a b := fun w hw => by
          have hlt' := ordAdd_strict_mono (a := a) ob hlt
          rcases mem_succ.mp hw with hw | rfl
          · exact (ord_ordAdd oa ob).mem_trans hlt' hw
          · exact hlt'
        exact .inl (hsub z hzy)
      · exact mem_succ.mp hzy
  · rintro (hz | rfl)
    · exact .inr ⟨succ (ordAdd a b), (mem_repl d).mpr ⟨b, self_mem_succ b, rfl⟩,
        mem_succ.mpr (.inl hz)⟩
    · exact .inr ⟨succ (ordAdd a b), (mem_repl d).mpr ⟨b, self_mem_succ b, rfl⟩,
        self_mem_succ _⟩

theorem ordAdd_left_cancel {a b c : V} (ob : Ord b) (oc : Ord c)
    (heq : ordAdd a b = ordAdd a c) : b = c := by
  rcases ob.trichotomy oc with hlt | rfl | hgt
  · have h := ordAdd_strict_mono (a := a) oc hlt
    rw [heq] at h
    exact (mem_not_self _ h).elim
  · rfl
  · have h := ordAdd_strict_mono (a := a) ob hgt
    rw [heq] at h
    exact (mem_not_self _ h).elim

/-- `A` is a set of ordinals of order type `ω`. -/
def OrderTypeOmega (A : V) : Prop :=
  ∃ f : V, IsFun f (omega V) A ∧
    (∀ n, n ∈ omega V → Ord (app f n)) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app f m ∈ app f n) ∧
    (∀ y, y ∈ A → ∃ n, n ∈ omega V ∧ app f n = y)

/-- `[Ord]^ω`-proto Rank-Berkeley property: for every ordinal `ζ > δ` and every
bounded order-type-`ω` set of ordinals `A ⊆ ζ` (`A ∈ V_ζ`), there is an elementary
embedding `j : V_ζ ≺ V_ζ` with `crit(j) < δ` and `j(A) = A`. -/
def OrdOmegaProtoRankBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ ζ A : V, Ord ζ → δ ∈ ζ → A ∈ vRank ζ → A ⊆ ζ → OrderTypeOmega A →
    ∃ j c : V, Elementary (vRank ζ) j ∧ CriticalAt j c ∧ c ∈ δ ∧ app j A = A

theorem OrderTypeOmega.pointwise_fixed {M j A f : V}
    (hM : TransSet M) (e : Elementary M j) (hAM : A ∈ M)
    (hf : IsFun f (omega V) A)
    (_ho : ∀ n, n ∈ omega V → Ord (app f n))
    (hmono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app f m ∈ app f n)
    (honto : ∀ y, y ∈ A → ∃ n, n ∈ omega V ∧ app f n = y)
    (hfixA : app j A = A) :
    ∀ n, n ∈ omega V → app j (app f n) = app f n := by
  have frag := e.fragment hM
  have hmemA : ∀ n, n ∈ omega V → app f n ∈ M := fun n hn => hM A hAM _ (hf.app hn)
  have jA_mem : ∀ x, x ∈ A → app j x ∈ A := fun x hx => hfixA ▸ frag.maps hM hAM hx
  apply omega_induction (fun n => app j (app f n) = app f n) (by definable)
  · -- Base `n = ∅`: `app f ∅` is the least element of `A`!
    have hj0A : app j (app f ∅) ∈ A := jA_mem _ (hf.app empty_mem_omega)
    obtain ⟨m, hm, hmeq⟩ := honto _ hj0A
    rcases (ord_of_mem_omega hm).trichotomy ord_empty with hlt | rfl | hgt
    · exact (not_mem_empty m hlt).elim
    · exact hmeq.symm
    · -- `∅ ∈ m`, so `app f ∅ ∈ app f m = app j (app f ∅)`.
      -- Since `app j A = A`, `∃ x ∈ M, x ∈ A ∧ app j x = app f ∅`!
      -- Wait: `app f ∅ ∈ A` and `∀ y ∈ A, app f ∅ = y ∨ app f ∅ ∈ y`!
      -- By elementarity of `j` for `∃ x, x ∈ A ∧ ∀ y, y ∈ A → x = y ∨ x ∈ y`?
      -- Even simpler! `∀ y ∈ M, y ∈ A → y ∉ app f ∅` holds!
      -- Apply `Elementary M j` to `φ := all (imp (mem none A) (neg (mem none x)))`!
      have hmin0 : ∀ y, y ∈ M → y ∈ A → y ∉ app f ∅ := by
        intro y _ hyA hy0
        obtain ⟨k, hk, rfl⟩ := honto y hyA
        rcases (ord_of_mem_omega hk).trichotomy ord_empty with hlt | rfl | hgt'
        · exact not_mem_empty k hlt
        · exact mem_not_self _ hy0
        · exact mem_asymm hy0 (hmono ∅ k empty_mem_omega hk hgt')
      let φ : Formula (Option Bool) :=
        Formula.all (Formula.imp (Formula.mem none (some true))
          (Formula.neg (Formula.mem none (some false))))
      let v : Option Bool → V := fun | some true => A | some false => app f ∅ | none => A
      have hv : ∀ i, v i ∈ M := fun
        | some true => hAM | some false => hmemA ∅ empty_mem_omega | none => hAM
      have hsat1 : φ.sat M v := by
        simp only [φ, Formula.sat, Formula.sat_imp, extendEnv, v]
        exact hmin0
      have hsat2 := (e.2 φ v hv).mp hsat1
      simp only [φ, Formula.sat, Formula.sat_imp, extendEnv, v, hfixA] at hsat2
      have hlt0 : app f ∅ ∈ app j (app f ∅) := hmeq ▸ hmono ∅ m empty_mem_omega hm hgt
      exact (hsat2 (app f ∅) (hmemA ∅ empty_mem_omega) (hf.app empty_mem_omega) hlt0).elim
  · -- Inductive step `n → succ n`: `app f (succ n)` is the least element of `A` above `app f n`!
    intro n hn ih
    have hjsA : app j (app f (succ n)) ∈ A := jA_mem _ (hf.app (succ_mem_omega hn))
    obtain ⟨m, hm, hmeq⟩ := honto _ hjsA
    have hgt_n : app f n ∈ app j (app f (succ n)) := by
      have h1 := (frag.preserves (hmemA n hn) (hmemA (succ n) (succ_mem_omega hn))).mp
        (hmono n (succ n) hn (succ_mem_omega hn) (self_mem_succ n))
      rwa [ih] at h1
    rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega (succ_mem_omega hn)) with
      hlt | rfl | hgt
    · -- `m ∈ succ n`, so `m ∈ n ∨ m = n`, contradicting `app f n ∈ app f m`!
      rw [← hmeq] at hgt_n
      rcases mem_succ.mp hlt with hmn | rfl
      · exact (mem_asymm hgt_n (hmono m n hm hn hmn)).elim
      · exact (mem_not_self _ hgt_n).elim
    · exact hmeq.symm
    · -- `succ n ∈ m`, so `app f n ∈ app f (succ n) ∈ app f m = app j (app f (succ n))`!
      -- Apply `Elementary M j` to `∀ y ∈ A, a ∈ y → y ∉ b` at `(A, app f n, app f (succ n))`!
      have hminS : ∀ y, y ∈ M → y ∈ A → app f n ∈ y → y ∉ app f (succ n) := by
        intro y _ hyA hny hys
        obtain ⟨k, hk, rfl⟩ := honto y hyA
        have hnk : n ∈ k := by
          rcases (ord_of_mem_omega hn).trichotomy (ord_of_mem_omega hk) with h | rfl | h
          · exact h
          · exact (mem_not_self _ hny).elim
          · exact (mem_asymm hny (hmono k n hk hn h)).elim
        have hsn_le : succ n ⊆ k := fun u hu => by
          rcases mem_succ.mp hu with h | rfl
          · exact (ord_of_mem_omega hk).mem_trans hnk h
          · exact hnk
        rcases ((ord_of_mem_omega (succ_mem_omega hn)).subset_iff
            (ord_of_mem_omega hk)).mp hsn_le with hlt' | rfl
        · exact mem_asymm hys (hmono (succ n) k (succ_mem_omega hn) hk hlt')
        · exact mem_not_self _ hys
      let φ : Formula (Fin 3) :=
        Formula.all (Formula.imp (Formula.mem none (some ⟨0, by decide⟩))
          (Formula.imp (Formula.mem (some ⟨1, by decide⟩) none)
            (Formula.neg (Formula.mem none (some ⟨2, by decide⟩)))))
      let v : Fin 3 → V := fun i => match i.val with
        | 0 => A
        | 1 => app f n
        | _ => app f (succ n)
      have hv : ∀ i, v i ∈ M := by
        intro ⟨k, hk⟩
        match k, hk with
        | 0, _ => exact hAM
        | 1, _ => exact hmemA n hn
        | 2, _ => exact hmemA (succ n) (succ_mem_omega hn)
      have hsat1 : φ.sat M v := by
        simp only [φ, Formula.sat, Formula.sat_imp, extendEnv, v]
        exact hminS
      have hsat2 := (e.2 φ v hv).mp hsat1
      simp only [φ, Formula.sat, Formula.sat_imp, extendEnv, v, hfixA, ih] at hsat2
      have hltS : app f (succ n) ∈ app j (app f (succ n)) :=
        hmeq ▸ hmono (succ n) m (succ_mem_omega hn) hm hgt
      exact (hsat2 (app f (succ n)) (hmemA (succ n) (succ_mem_omega hn))
        (hf.app (succ_mem_omega hn))
        (hmono n (succ n) hn (succ_mem_omega hn) (self_mem_succ n)) hltS).elim

end
end Bk
