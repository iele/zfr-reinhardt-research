import Upper

/-!
# Local rows of least moved ordinals

At level h the domain of each candidate is determined by h alone.
An admissible candidate respects the values of the earlier rows at fixed
lists. Recursion in two different initial segments gives the same rows
on their intersection. This lets different maps use different domains.
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

def LocalRespects (G k t : V) : Prop :=
  ∀ s, ListAt k s → app t s = s → app (app G k) s ∈ k →
    app t (app (app G k) s) = app (app G k) s

def RowGood (h G t : V) : Prop :=
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (∀ k, k ∈ h → app t k = k → Tests (succ h) k t ∧ LocalRespects G k t)

def rowMoves (h G s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
    RowGood h G t ∧ Pass h s t ∧ app t x ≠ x)

def localMakeRow (h G : V) : V :=
  graph (arena (succ h)) (fun s => first (rowMoves h G s))

def localRecord (θ : V) := recGraph θ (fun x y => x ∈ y) localMakeRow

def LocalGood (h t : V) : Prop :=
  RowGood h (localRecord (succ h)) t

def row (h s : V) : V :=
  app (app (localRecord (succ h)) h) s

section Formulas
variable {Γ : Ctx V} {θ h s t G : Γ.I → V}

theorem LocalRespects_df (dG : DT Γ G) (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => LocalRespects (G i) (h i) (t i)) := by
  unfold LocalRespects
  definable

theorem RowGood_df (dh : DT Γ h) (dG : DT Γ G) (dt : DT Γ t) :
    DP Γ (fun i => RowGood (h i) (G i) (t i)) := by
  unfold RowGood
  definable

theorem rowMoves_df (dh : DT Γ h) (dG : DT Γ G) (ds : DT Γ s) :
    DT Γ (fun i => rowMoves (h i) (G i) (s i)) := by
  unfold rowMoves
  definable

theorem localMakeRow_df (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => localMakeRow (h i) (G i)) := by
  unfold localMakeRow
  definable

theorem localRecord_df (dθ : DT Γ θ) :
    DT Γ (fun i => localRecord (θ i)) := by
  unfold localRecord
  definable

theorem LocalGood_df (dh : DT Γ h) (dt : DT Γ t) :
    DP Γ (fun i => LocalGood (h i) (t i)) := by
  unfold LocalGood
  definable

theorem row_df (dh : DT Γ h) (ds : DT Γ s) :
    DT Γ (fun i => row (h i) (s i)) := by
  unfold row
  definable

end Formulas

variable {θ δ G H h k s t x : V}

theorem mem_rowMoves : x ∈ rowMoves h G s ↔ x ∈ h ∧
    ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      RowGood h G t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by definable)

theorem RowGood.agree (he : ∀ k, k ∈ h → app G k = app H k)
    (hg : RowGood h G t) : RowGood h H t := by
  refine ⟨hg.1, ?_⟩
  intro k hk e
  have r := hg.2 k hk e
  refine ⟨r.1, ?_⟩
  unfold LocalRespects
  rw [← he _ hk]
  exact r.2

theorem localMakeRow_agree (he : ∀ k, k ∈ h → app G k = app H k) :
    localMakeRow h G = localMakeRow h H := by
  have eq : ∀ s, rowMoves h G s = rowMoves h H s := by
    intro s
    apply ext
    intro x
    rw [mem_rowMoves, mem_rowMoves]
    constructor
    · rintro ⟨hx, t, ht, g, p, m⟩
      exact ⟨hx, t, ht, RowGood.agree he g, p, m⟩
    · rintro ⟨hx, t, ht, g, p, m⟩
      exact ⟨hx, t, ht, RowGood.agree (fun k hk => (he k hk).symm) g, p, m⟩
  exact congrArg (graph (arena (succ h))) (funext fun s => congrArg first (eq s))

theorem localMakeRow_local (ot : Ord θ) :
    PredLocal θ (fun x y => x ∈ y) localMakeRow := by
  intro h hh u v he
  exact localMakeRow_agree fun k hk => app_eq_on (he k (ot.mem_trans hh hk) hk)

theorem localRecord_eq (ot : Ord θ) (hh : h ∈ θ) :
    app (localRecord θ) h = localMakeRow h (localRecord θ) :=
  (mem_wfOn θ).rec_eq (by definable) (by definable) (localMakeRow_local ot) hh

/-- The two tables agree at every ordinal in their common domain. -/
theorem localRecord_agree (ot : Ord θ) (oh : Ord h) (kt : k ∈ θ) (kh : k ∈ h) :
    app (localRecord θ) k = app (localRecord h) k := by
  refine ot.induction
    (fun u => u ∈ h → app (localRecord θ) u = app (localRecord h) u)
    (by definable) ?_ k kt kh
  intro u ut ih uh
  rw [localRecord_eq ot ut, localRecord_eq oh uh]
  exact localMakeRow_agree fun v vu => ih v vu (oh.mem_trans uh vu)

theorem LocalGood.low (g : LocalGood h t) :
    ∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x) := g.1

theorem LocalGood.test (g : LocalGood h t) (_oh : Ord h) (hk : k ∈ h)
    (fix : app t k = k) : Tests (succ h) k t := (g.2 k hk fix).1

theorem LocalGood.protect (g : LocalGood h t) (oh : Ord h) (hk : k ∈ h)
    (fix : app t k = k) (ls : ListAt k s) (fs : app t s = s)
    (inK : row k s ∈ k) : app t (row k s) = row k s := by
  have e := localRecord_agree oh.succ (oh.mem hk).succ
    (mem_succ.mpr (Or.inl hk)) (self_mem_succ k)
  have r := (g.2 k hk fix).2 s ls fs
  rw [e] at r
  exact r inK

theorem row_eq (oh : Ord h) (ls : ListAt h s) :
    row h s = first (rowMoves h (localRecord (succ h)) s) := by
  have hs := arena_countable oh.succ (oh.succ.mem_subset (self_mem_succ h)) ls
  rw [row, localRecord_eq oh.succ (self_mem_succ h), localMakeRow,
    app_graph (by definable) hs]

/-- The least move is at most the move given by any one witness. -/
theorem row_min (oh : Ord h) (ls : ListAt h s)
    (hx : x ∈ rowMoves h (localRecord (succ h)) s) :
    row h s ∈ rowMoves h (localRecord (succ h)) s ∧ row h s ⊆ x := by
  let a := rowMoves h (localRecord (succ h)) s
  have sub : a ⊆ h := fun _ hy => (mem_rowMoves.mp hy).1
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub (neEmpty_of_mem hx)
  have eq : first a = z := by
    apply desc_eq (p := fun y => y ∈ a ∧ ∀ u, u ∈ a → y ⊆ u) ⟨hz, hmin⟩
    intro y hy
    exact ext fun u => ⟨hy.2 z hz u, hmin y hy.1 u⟩
  rw [(row_eq oh ls).trans eq]
  exact ⟨hz, hmin x hx⟩

theorem Good.toRowGood (g : Good (succ h) G h t) (oh : Ord h) :
    RowGood h G t := by
  refine ⟨g.1, ?_⟩
  intro k hk fix
  have r := g.2 k hk fix
  refine ⟨r.1, ?_⟩
  intro s ls
  exact r.2 s (arena_countable oh.succ (oh.succ.mem_subset (mem_succ.mpr (Or.inl hk))) ls)

/-- A single response puts a moved point below δ in the local search.
Minimality keeps the selected point below δ without adding δ to the
definition of a row. -/
theorem WeakProto.localWitness (pr : WeakProto δ) (oh : Ord h) (dh : δ ⊆ h)
    (wf : WFOn (KW h h) (KRel h h)) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have c := ((control_lower (succ h) (localRecord (succ h))).and
    (control_fixed h)).and (control_fixed s)
  obtain ⟨q, x, hq, hx, _, ⟨m, eqh⟩, eqs⟩ := pr.2.obtain_control c
  let f := graph (arena (succ h)) (app q)
  have d : T₁ (app q) := by definable
  have r : Agree (succ h) q f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh eqh r).toRowGood oh
  have pass := m.passing oh.succ hh eqh r wf ls each eqs
  have hxh := dh _ hx
  have moved : app f x ≠ x := by
    rw [r _ (arena_ord oh.succ (oh.succ.mem_trans hh hxh))]
    exact hq.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hxh, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨pr.1.subset_mem (oh.mem hr) hx le, w⟩

end
end Bk
