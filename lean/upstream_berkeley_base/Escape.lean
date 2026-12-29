import Upper

/-!
# An ordinal image cannot be predicted from a fixed small restriction

Consider an arbitrary definable operation F on two sets. For any alleged
proto-Berkeley ordinal δ we can defeat the prediction j(h) = F(h,j|δ) at
some thin ordinal h containing δ. The map can also satisfy any prescribed
test obtainable by control, uniformly for heights in a given ordinal.

There is no cofinality assumption. We bound the outputs for every code in
the set of all δ-to-δ functions, then diagonalize over a sequence of
length δ indexed by the ordinals moved by the response.
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def aboveSet (A : V) : V := succ (un (sep A Ord))

theorem aboveSet_df {Γ : Ctx V} {a : Γ.I → V} (ha : DT Γ a) :
    DT Γ (fun i => aboveSet (a i)) := by
  unfold aboveSet
  definable

theorem ord_aboveSet (A : V) : Ord (aboveSet A) :=
  (ord_un_of_ord_members (fun _ h => ((mem_sep defOrd).mp h).2)).succ

theorem mem_aboveSet {x A : V} (ox : Ord x) (hx : x ∈ A) : x ∈ aboveSet A :=
  (ord_aboveSet A).subset_mem ox (self_mem_succ _)
    (fun _ hy => mem_un.mpr ⟨x,(mem_sep defOrd).mpr ⟨hx,ox⟩,hy⟩)

/-- Choose a thin ordinal strictly above all the ordinals in a set. -/
def past (A : V) : V :=
  desc (fun h => Ord h ∧ Thin h ∧ aboveSet A ∈ h ∧
    ∀ x, Ord x → Thin x → aboveSet A ∈ x → h ⊆ x)

theorem past_df {Γ : Ctx V} {a : Γ.I → V} (ha : DT Γ a) :
    DT Γ (fun i => past (a i)) := by
  unfold past
  definable

theorem past_spec (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h) (A : V) :
    Ord (past A) ∧ Thin (past A) ∧ (∀ x, Ord x → x ∈ A → x ∈ past A) := by
  obtain ⟨h,oh,th,hi⟩ := many _ (ord_aboveSet A)
  let P := fun (b : V) => Thin b ∧ aboveSet A ∈ b
  have dp : D₁ P := by unfold P; definable
  have mh : h ∈ sep (succ h) P := (mem_sep dp).mpr ⟨self_mem_succ _,th,hi⟩
  obtain ⟨m,hm,least⟩ := oh.succ.minimal
    (fun _ hx => ((mem_sep dp).mp hx).1) (neEmpty_of_mem mh)
  obtain ⟨bm,tm,im⟩ := (mem_sep dp).mp hm
  have om := oh.succ.mem bm
  have low : ∀ x, Ord x → Thin x → aboveSet A ∈ x → m ⊆ x := by
    intro x ox tx ix
    by_cases bx : x ∈ succ h
    · exact least x ((mem_sep dp).mpr ⟨bx,tx,ix⟩)
    · exact fun _ z => oh.succ.of_not_mem ox bx _ (oh.succ.mem_trans bm z)
  have eq : past A = m := by
    unfold past
    apply desc_eq ⟨om,tm,im,low⟩
    rintro x ⟨ox,tx,ix,minx⟩
    exact ext fun z => ⟨minx m om tm im z,low x ox tx ix z⟩
  rw [eq]
  exact ⟨om,tm,fun _ ox hx => om.mem_trans im (mem_aboveSet ox hx)⟩

variable {δ : V} {F : V → V → V}

/-- The arguments of a prediction are an earlier height and a small map. -/
def nextTest (δ : V) (F : V → V → V) (i H : V) : V :=
  past (bin (up δ δ)
    (un (repl i (fun x => repl (funcs δ δ) (fun z => F (app H x) z)))))

theorem nextTest_def (δ : V) (df : T₂ F) : T₂ (nextTest δ F) := by
  unfold nextTest
  definable

theorem nextTest_local (od : Ord δ) (df : T₂ F) :
    PredLocal δ (fun x y => x ∈ y) (nextTest δ F) := by
  intro i hi u v eq
  let B := fun H x => repl (funcs δ δ) (fun z => F (app H x) z)
  have same : repl i (B u) = repl i (B v) := by
    apply ext
    intro y
    have du : T₁ (B u) := by unfold B; definable
    have dv : T₁ (B v) := by unfold B; definable
    have r : ∀ x, x ∈ i → B u x = B v x := by
      intro x hx
      unfold B
      rw [app_eq_on (eq x (od.mem_trans hi hx) hx)]
    rw [mem_repl du,mem_repl dv]
    exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx,e.trans (r _ hx)⟩,
      fun ⟨x,hx,e⟩ => ⟨x,hx,e.trans (r _ hx).symm⟩⟩
  exact congrArg (fun s => past (bin (up δ δ) (un s))) same

theorem test_sequence (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    (od : Ord δ) (df : T₂ F) :
    ∃ H : V, ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F (app H x) z) → F (app H x) z ∈ app H i := by
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ F)
  refine ⟨H,?_⟩
  intro i hi
  have ev : app H i = nextTest δ F i H :=
    (mem_wfOn δ).rec_eq (by definable) (nextTest_def _ df) (nextTest_local od df) hi
  rw [ev]
  let B := fun x => repl (funcs δ δ) (fun z => F (app H x) z)
  have db : T₁ B := by unfold B; definable
  obtain ⟨o,t,cover⟩ := past_spec many (bin (up δ δ) (un (repl i B)))
  refine ⟨o,t,cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))),?_⟩
  intro x hx z hz ofv
  have dz : T₁ (F (app H x)) := by definable
  exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
    ⟨B x,(mem_repl db).mpr ⟨x,hx,rfl⟩,(mem_repl dz).mpr ⟨z,hz,rfl⟩⟩)))

/-- A single request defeats any proposed first-order prediction. The
prediction need not be ordinal-valued at unrealized arguments. -/
theorem WeakProto.escape (pr : WeakProto δ)
    (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    (df : T₂ F) {P : V → V → Prop}
    (req : ∀ θ : V, Ord θ → Control (fun j => ∀ h, h ∈ θ → Thin h → P h j)) :
    ∃ h j : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ P h j ∧
      app j h ≠ F h (graph δ (app j)) := by
  obtain ⟨H,spec⟩ := test_sequence many pr.1 df
  let θ := aboveSet (repl δ (app H))
  have ot : Ord θ := ord_aboveSet _
  have d : T₁ (app H) := by definable
  have b : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (spec _ hi).1 ((mem_repl d).mpr ⟨i,hi,rfl⟩)
  have tests := ((control_action δ).and (control_op1 δ (app H) d)).and (req θ ot)
  obtain ⟨j,c,cp,hc,_,⟨act,eval⟩,use⟩ := pr.2.obtain_control tests
  have cc := (act.increasing pr.1 hc).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh,th,dh,_⟩ := spec c hc
  refine ⟨app H c,j,oh,th,dh,use _ (b _ hc) th,?_⟩
  intro eq
  have ev := (eval _ hc).symm.trans eq
  have z : graph δ (app j) ∈ funcs δ δ :=
    mem_funcs.mpr (isFun_graph (by definable) act.ord)
  have all := spec (app j c) (act.ord _ hc)
  have ofv : Ord (F (app H c) (graph δ (app j))) := ev ▸ all.1
  have lt := all.2.2.2 _ cc _ z ofv
  rw [←ev] at lt
  exact mem_not_self _ lt

/-- Find the common restriction before constructing any list of tests.
If every profile determined a unique output height, the resulting
description (defaulting to the empty set) would be a prediction. -/
theorem WeakProto.fork (pr : WeakProto δ)
    (many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h)
    {P : V → V → Prop} (dp : D₂ P)
    (req : ∀ θ : V, Ord θ → Control (fun j => ∀ h, h ∈ θ → Thin h → P h j))
    (ord : ∀ h j, P h j → Ord (app j h)) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ P h d ∧ P h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  let F := fun (h z : V) => desc (fun k => ∃ i : V,
    P h i ∧ graph δ (app i) = z ∧ app i h = k)
  have df : T₂ F := by unfold F; definable
  obtain ⟨h,j,oh,th,dh,pj,bad⟩ := pr.escape many df req
  have wit : ∃ i : V, P h i ∧ graph δ (app i) = graph δ (app j) ∧
      app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F
    apply desc_eq ⟨j,pj,rfl,rfl⟩
    rintro k ⟨i,pi,eq,rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i,pi,eq,ne⟩
  obtain ⟨i,pi,eq,ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx,eq,app_graph dj hx]
  rcases (ord h i pi).trichotomy (ord h j pj) with lt|same|gt
  · exact ⟨h,i,j,oh,th,dh,pi,pj,lt,matchOn⟩
  · exact (ne same).elim
  · exact ⟨h,j,i,oh,th,dh,pj,pi,gt,fun x hx => (matchOn x hx).symm⟩

end
end Bk
