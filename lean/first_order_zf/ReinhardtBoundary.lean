import Verify

/-!
# Reinhardt / Totally Reinhardt Boundary Theorems & TwoMaps Audit

Machine-checked boundary theorems in every model of first-order ZF (`ModelsZFAxioms V`),
derived from the single-proto-Berkeley obstruction (`TwoMaps.lean`) and its exact
two-call decomposition:

1. **Relativization & Restriction (`Elementary.restrict`)**: Any elementary self-embedding
   `j : N → N` of a transitive set `N` fixing a transitive element `M ∈ N` restricts to
   an elementary self-embedding `graph M (app j) : M → M`.
2. **Theorem 1 (`no_uniform_param_fixing`)**: In every model of ZF, no ordinal `δ` can
   uniformly bound the critical points (or moved ordinals) of parameter-fixing elementary
   embeddings `j : N → N`; equivalently, for every ordinal `δ` there is a single
   transitive set `M` with `δ ∈ M` admitting no elementary (or 4-formula `Fragment`)
   self-embedding moving any ordinal below `δ`.
3. **Theorem 2 (`no_bounded_totally_reinhardt`, `unbounded_witnesses_for_param_fixing`)**:
   For every ordinal `δ` there is a single transitive witness `M` with `δ ∈ M` such that
   every elementary self-embedding `j : N → N` of ANY transitive set `N ∋ M` fixing `M`
   fixes every ordinal below `δ` and has `crit(j) ≥ δ`.
4. **Exact TwoMaps Decomposition (`twoMaps_decomposition`, `fork_control_exists`)**:
   Separates `WeakProto.impossible` cleanly into:
   - Call (i): `TwoMapsFork δ` (obtained from ONE `δ`-definable `Control` parameter), and
   - Call (ii): `HasLocalCandidate δ` (the ONLY place where the countable ultrafilter list
     `s : ω → KW h h` enters).
5. **Theorem A (`no_fork_and_fragment_omega_ord_fixing`,
   `no_fork_and_elementary_omega_ord_fixing`)**:
   In BOTH the 4-formula `Fragment` setting (without full `V_τ` elementarity) AND the pure
   `Elementary M q` setting (with zero `Control` tables), fixing the countable (`ω`-indexed)
   sequence of Ketonen ranks `n ↦ app (kRank h h) (app s n)` (an `ω`-sequence of ordinals
   below any thin `L > h`) — even pointwise — forces `q` to fix every ultrafilter `app s n`
   and combines with `TwoMapsFork δ` to yield `False`.
-/

set_option autoImplicit false

namespace Bk

namespace Boundary
noncomputable section

variable {V : Type} [ZF V]

/-! ## Section 1: Formula Satisfaction Helpers, Relativization, and Restriction -/

theorem sat_ex {α : Type} {M : V} {v : α → V} {φ : Formula (Option α)} :
    φ.ex.sat M v ↔ ∃ x, x ∈ M ∧ φ.sat M (extendEnv v x) := by
  simp only [Formula.ex, Formula.sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun x hx hφ => hn ⟨x, hx, hφ⟩
  · rintro ⟨x, hx, hφ⟩ hall
    exact hall x hx hφ

theorem sat_relativize {α β : Type} (φ : Formula α) {N M : V} (hMN : M ⊆ N)
    {v : α → V} {w : β → V} (m : β) (r : α → β)
    (em : w m = M) (er : ∀ a, w (r a) = v a) :
    (Audit.relativize φ m r).sat N w ↔ φ.sat M v := by
  induction φ generalizing β with
  | eq i j => simp only [Audit.relativize, Formula.sat, er]
  | mem i j => simp only [Audit.relativize, Formula.sat, er]
  | neg φ ih => exact not_congr (ih _ _ em er)
  | and φ ψ ih ik => exact and_congr (ih _ _ em er) (ik _ _ em er)
  | all φ ih =>
    simp only [Audit.relativize, Formula.sat, Formula.sat_imp, extendEnv, em]
    constructor
    · intro h x hx
      refine (ih (w := extendEnv w x) (some m) (Option.map r) em ?_).mp (h x (hMN x hx) hx)
      intro i
      cases i with
      | none => rfl
      | some a => exact er a
    · intro h x _ hx
      refine (ih (w := extendEnv w x) (some m) (Option.map r) em ?_).mpr (h x hx)
      intro i
      cases i with
      | none => rfl
      | some a => exact er a

/-- Any elementary self-embedding of a transitive set `N` fixing a transitive element
`M ∈ N` restricts to an elementary self-embedding of `M`. -/
theorem Elementary.restrict {N M j : V} (hN : TransSet N) (_hM : TransSet M)
    (hMN : M ∈ N) (ej : Elementary N j) (fixM : app j M = M) :
    Elementary M (graph M (app j)) := by
  have hsub : M ⊆ N := hN M hMN
  have d : T₁ (app j) := by definable
  have fN : Fragment N j := ej.fragment hN
  have hclosed : ∀ x, x ∈ M → app j x ∈ M := by
    intro x hx
    have hm := (fN.preserves (hsub x hx) hMN).mp hx
    rwa [fixM] at hm
  refine ⟨isFun_graph d hclosed, ?_⟩
  intro ι φ v hv
  let w : Option ι → V := extendEnv v M
  have hw : ∀ k, w k ∈ N := by
    intro k
    cases k with
    | none => exact hMN
    | some i => exact hsub _ (hv i)
  have h1 : (Audit.relativize φ none some).sat N w ↔ φ.sat M v :=
    sat_relativize φ hsub none some rfl (fun _ => rfl)
  have h2 : (Audit.relativize φ none some).sat N (fun k => app j (w k)) ↔
      φ.sat M (fun i => app (graph M (app j)) (v i)) := by
    apply sat_relativize φ hsub none some
    · exact fixM
    · intro a
      exact (app_graph d (hv a)).symm
  exact h1.symm.trans ((ej.2 (Audit.relativize φ none some) w hw).trans h2)

/-- Moving any ordinal below an ordinal `δ` yields a critical point below `δ`. -/
theorem exists_critical_of_moved {δ j : V} (od : Ord δ)
    (hm : ∃ x, x ∈ δ ∧ app j x ≠ x) :
    ∃ c, CriticalAt j c ∧ c ∈ δ := by
  let S := sep δ (fun x => app j x ≠ x)
  have dp : D₁ (fun x => app j x ≠ x) := by definable
  have hsub : S ⊆ δ := fun _ hx => ((mem_sep dp).mp hx).1
  obtain ⟨x, hx, hne⟩ := hm
  have hneS : S ≠ ∅ := neEmpty_of_mem ((mem_sep dp).mpr ⟨hx, hne⟩)
  obtain ⟨c, hcS, hmin⟩ := od.minimal hsub hneS
  obtain ⟨hcδ, hne_c⟩ := (mem_sep dp).mp hcS
  refine ⟨c, ⟨od.mem hcδ, hne_c, ?_⟩, hcδ⟩
  intro y hy
  apply Classical.byContradiction
  intro hny
  have hyS : y ∈ S := (mem_sep dp).mpr ⟨od.mem_trans hcδ hy, hny⟩
  exact mem_not_self y (hmin y hyS y hy)

theorem CriticalAt.ge_of_fixes {δ j c : V} (od : Ord δ)
    (hfix : ∀ x, x ∈ δ → app j x = x) (cp : CriticalAt j c) :
    c ∉ δ ∧ δ ⊆ c := by
  have hnot : c ∉ δ := fun hc => cp.2.1 (hfix c hc)
  exact ⟨hnot, od.of_not_mem cp.1 hnot⟩

/-! ## Section 2: Boundary Theorems for Reinhardt / Totally Reinhardt / Parameter-Fixing -/

/-- Core rigidity barrier: for every ordinal `δ` there is a single transitive set `M ∋ δ`
that resists every 4-formula `Fragment` self-embedding moving an ordinal below `δ`, and
consequently forces every elementary self-embedding of ANY transitive `N ∋ M` fixing `M`
to fix every ordinal below `δ` and have `crit(j) ≥ δ`. -/
theorem exists_rigid_below {δ : V} (od : Ord δ) :
    ∃ M : V, TransSet M ∧ δ ∈ M ∧
      (∀ j, Fragment M j → ∀ x, x ∈ δ → app j x = x) ∧
      (∀ j, Elementary M j → ∀ x, x ∈ δ → app j x = x) ∧
      (∀ N j, TransSet N → M ∈ N → Elementary N j → app j M = M →
        (∀ x, x ∈ δ → app j x = x) ∧ (∀ c, CriticalAt j c → c ∉ δ ∧ δ ⊆ c)) := by
  have hnot : ∃ M : V, TransSet M ∧ δ ∈ M ∧
      ¬ ∃ j c, Fragment M j ∧ CriticalAt j c ∧ c ∈ δ := by
    apply Classical.byContradiction
    intro hall
    apply no_weak_proto δ
    refine ⟨od, ?_⟩
    intro M hM hdM
    apply Classical.byContradiction
    intro hno
    exact hall ⟨M, hM, hdM, fun ⟨j, c, fj, cp, hc⟩ => hno ⟨j, c, fj, cp, hc, trivial⟩⟩
  obtain ⟨M, hM, hdM, hno⟩ := hnot
  have hfrag : ∀ j, Fragment M j → ∀ x, x ∈ δ → app j x = x := by
    intro j fj x hx
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, cp, hc⟩ := exists_critical_of_moved od ⟨x, hx, hne⟩
    exact hno ⟨j, c, fj, cp, hc⟩
  have helem : ∀ j, Elementary M j → ∀ x, x ∈ δ → app j x = x :=
    fun j ej => hfrag j (ej.fragment hM)
  refine ⟨M, hM, hdM, hfrag, helem, ?_⟩
  intro N j hN hMN ej fixM
  have er : Elementary M (graph M (app j)) := Elementary.restrict hN hM hMN ej fixM
  have d : T₁ (app j) := by definable
  have hfix : ∀ x, x ∈ δ → app j x = x := by
    intro x hx
    have hxM : x ∈ M := hM δ hdM x hx
    rw [← app_graph d hxM]
    exact helem (graph M (app j)) er x hx
  exact ⟨hfix, fun c cp => CriticalAt.ge_of_fixes od hfix cp⟩

/-- Theorem 1 (Uniform parameter-fixing obstruction, transitive-superset form). -/
def UniformParamFixing (δ : V) : Prop :=
  Ord δ ∧ ∀ a : V, ∃ N j c : V,
    TransSet N ∧ δ ∈ N ∧ a ∈ N ∧ Elementary N j ∧ app j a = a ∧
    CriticalAt j c ∧ c ∈ δ

/-- Theorem 1 (Prescribed-domain form: fixing `a` on every transitive `M ∋ δ, a`). -/
def UniformParamFixingAll (δ : V) : Prop :=
  Ord δ ∧ ∀ a M : V, TransSet M → δ ∈ M → a ∈ M →
    ∃ j c : V, Elementary M j ∧ app j a = a ∧ CriticalAt j c ∧ c ∈ δ

/-- Theorem 2 (Bounded Totally Reinhardt / bounded parameter-fixing principle):
even without assuming `δ ∈ N` or naming a critical point, no ordinal `δ` can bound a
moved ordinal for elementary self-embeddings fixing arbitrary parameters `a`. -/
def BoundedTotallyReinhardt (δ : V) : Prop :=
  Ord δ ∧ ∀ a : V, ∃ N j : V,
    TransSet N ∧ a ∈ N ∧ Elementary N j ∧ app j a = a ∧
    ∃ x, x ∈ δ ∧ app j x ≠ x

theorem no_bounded_totally_reinhardt : ¬ ∃ δ : V, BoundedTotallyReinhardt δ := by
  rintro ⟨δ, od, htr⟩
  obtain ⟨M, _, _, _, _, hbar⟩ := exists_rigid_below od
  obtain ⟨N, j, hN, hMN, ej, fixM, x, hx, hne⟩ := htr M
  exact hne ((hbar N j hN hMN ej fixM).1 x hx)

theorem no_uniform_param_fixing : ¬ ∃ δ : V, UniformParamFixing δ := by
  rintro ⟨δ, od, hu⟩
  apply no_bounded_totally_reinhardt (V := V)
  refine ⟨δ, od, fun a => ?_⟩
  obtain ⟨N, j, c, hN, _, haN, ej, fixa, cp, hc⟩ := hu a
  exact ⟨N, j, hN, haN, ej, fixa, c, hc, cp.2.1⟩

theorem no_uniform_param_fixing_all : ¬ ∃ δ : V, UniformParamFixingAll δ := by
  rintro ⟨δ, od, hu⟩
  apply no_uniform_param_fixing (V := V)
  refine ⟨δ, od, fun a => ?_⟩
  obtain ⟨N, hN, hop⟩ := exists_transSet (op δ a)
  obtain ⟨hdN, haN⟩ := op_parts hN hop
  obtain ⟨j, c, ej, fixa, cp, hc⟩ := hu a N hN hdN haN
  exact ⟨N, j, c, hN, hdN, haN, ej, fixa, cp, hc⟩

/-- Theorem 1 (Single counterexample transitive set `M_δ` with `δ ∈ M_δ`). -/
theorem exists_no_low_elementary {δ : V} (od : Ord δ) :
    ∃ M : V, TransSet M ∧ δ ∈ M ∧
      (∀ j, Elementary M j → ∀ x, x ∈ δ → app j x = x) ∧
      (∀ j c, Elementary M j → CriticalAt j c → c ∉ δ ∧ δ ⊆ c) := by
  obtain ⟨M, hM, hdM, _, helem, _⟩ := exists_rigid_below od
  exact ⟨M, hM, hdM, helem, fun j c ej cp => CriticalAt.ge_of_fixes od (helem j ej) cp⟩

/-- Theorem 2 (Unbounded critical-point witnesses for parameter-fixing):
for every ordinal `δ`, a SINGLE transitive set `M ∋ δ` forces every elementary
self-embedding `j : N → N` of ANY transitive `N ∋ M` fixing `M` to satisfy `crit(j) ≥ δ`. -/
theorem unbounded_witnesses_for_param_fixing {δ : V} (od : Ord δ) :
    ∃ M : V, TransSet M ∧ δ ∈ M ∧
      ∀ N j, TransSet N → M ∈ N → Elementary N j → app j M = M →
        (∀ x, x ∈ δ → app j x = x) ∧ (∀ c, CriticalAt j c → c ∉ δ ∧ δ ⊆ c) := by
  obtain ⟨M, hM, hdM, _, _, hbar⟩ := exists_rigid_below od
  exact ⟨M, hM, hdM, hbar⟩

/-- Corollary for a fixed transitive ambient `U` (e.g. a rank initial segment `V_Λ`):
if every parameter `a ∈ U` can be fixed by an elementary `j : U → U` moving some
ordinal below `δ`, then `U` must omit the witness `M_δ`. -/
theorem fixed_ambient_omits_barrier {U δ : V} (hU : TransSet U) (od : Ord δ)
    (hfixAll : ∀ a, a ∈ U → ∃ j, Elementary U j ∧ app j a = a ∧ ∃ x, x ∈ δ ∧ app j x ≠ x) :
    ∃ M : V, TransSet M ∧ δ ∈ M ∧ M ∉ U := by
  obtain ⟨M, hM, hdM, hbar⟩ := unbounded_witnesses_for_param_fixing od
  refine ⟨M, hM, hdM, ?_⟩
  intro hMU
  obtain ⟨j, ej, fixM, x, hx, hne⟩ := hfixAll M hMU
  exact hne ((hbar U j hU hMU ej fixM).1 x hx)

/-! ## Section 3: Exact Axiomatic Decomposition of `TwoMaps.lean` -/

/-- Call (i) interface of `TwoMaps.lean`: existence of two `Landing` maps at a thin
height `h > δ` agreeing on `δ` with `d(h) < e(h)`. -/
def TwoMapsFork (δ : V) : Prop :=
  ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
    app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x)

/-- Call (ii) interface of `TwoMaps.lean`: for every thin `h > δ` and every countable
list `s : ω → KW h h`, existence of an admissible local candidate passing `s` and moving
some ordinal below `δ`. -/
def HasLocalCandidate (δ : V) : Prop :=
  ∀ h s : V, Ord h → Thin h → δ ∈ h →
    ListAt h s → (∀ n, n ∈ omega V → app s n ∈ KW h h) →
    ∃ t, t ∈ testMaps h ∧ LocalGood h t ∧ Pass h s t ∧
      ∃ x, x ∈ δ ∧ app t x ≠ x

/-- Exact two-interface contradiction underlying `TwoMaps.lean`. -/
theorem twoMaps_decomposition {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ) (cand : HasLocalCandidate δ) : False := by
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := fork
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨t₀, ht₀, g₀, pass₀, x₀, hx₀, moved₀⟩ := cand h s oh th dh w.list w.each
  have hx₀h : x₀ ∈ h := oh.mem_trans dh hx₀
  obtain ⟨mem, le⟩ := row_min oh w.list (mem_rowMoves.mpr ⟨hx₀h, t₀, ht₀, g₀, pass₀, moved₀⟩)
  obtain ⟨hr, t, ht, g, pass, moved⟩ := mem_rowMoves.mp mem
  have xd : row h s ∈ δ := od.subset_mem (oh.mem hr) hx₀ le
  have xh : row h s ∈ h := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.1 _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

/-- Audit of Call (i): `TwoMapsFork δ` requires ONLY ONE `δ`-definable `Control` parameter
`p_fork` and ONE 4-formula `Fragment` self-embedding fixing `p_fork` and moving some
ordinal below `δ` (not even needing a critical point or any non-definable set). -/
theorem fork_control_exists {δ : V} (od : Ord δ) :
    ∃ p : V, ∀ {M j : V}, TransSet M → Fragment M j → p ∈ M → app j p = p →
      (∃ c, c ∈ δ ∧ app j c ≠ c) → TwoMapsFork δ := by
  let F := fun (h z : V) => desc (fun k => ∃ i : V,
    Landing h i ∧ graph δ (app i) = z ∧ app i h = k)
  have df : T₂ F := by unfold F; definable
  obtain ⟨H, spec⟩ := test_sequence (fun _ ha => exists_thin_above ha) od df
  let θ := aboveSet (repl δ (app H))
  have ot : Ord θ := ord_aboveSet _
  have dH : T₁ (app H) := by definable
  have b : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (spec _ hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  have tests := ((control_action δ).and (control_op1 δ (app H) dH)).and (control_landing θ ot)
  obtain ⟨p, hp⟩ := tests
  refine ⟨p, ?_⟩
  intro M j hM fj hpM fixp ⟨c, hc, hne⟩
  obtain ⟨⟨act, eval⟩, use⟩ := hp hM fj hpM fixp
  have cc := (act.increasing od hc).resolve_left (Ne.symm hne)
  obtain ⟨oh, th, dh, _⟩ := spec c hc
  have pj : Landing (app H c) j := use _ (b _ hc) th
  have bad : app j (app H c) ≠ F (app H c) (graph δ (app j)) := by
    intro eq
    have ev := (eval _ hc).symm.trans eq
    have z : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) act.ord)
    have all := spec (app j c) (act.ord _ hc)
    have ofv : Ord (F (app H c) (graph δ (app j))) := ev ▸ all.1
    have lt := all.2.2.2 _ cc _ z ofv
    rw [← ev] at lt
    exact mem_not_self _ lt
  have wit : ∃ i : V, Landing (app H c) i ∧ graph δ (app i) = graph δ (app j) ∧
      app i (app H c) ≠ app j (app H c) := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, nei⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨app H c, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (nei same).elim
  · exact ⟨app H c, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

/-! ## Section 4: Theorem A — Fixing ONLY the Countable Sequence of Ketonen Ranks Suffices -/

/-- The `ω`-indexed sequence of Ketonen ranks of a countable ultrafilter list `s`. -/
def kRankSeq (h s : V) : V :=
  graph (omega V) (fun n => app (kRank h h) (app s n))

theorem app_kRankSeq {h s n : V} (hn : n ∈ omega V) :
    app (kRankSeq h s) n = app (kRank h h) (app s n) :=
  app_graph (by definable) hn

theorem kRankSeq_isFun_thin {h L s : V} (oh : Ord h) (th : Thin h)
    (ol : Ord L) (tl : Thin L) (hl : h ∈ L)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    IsFun (kRankSeq h s) (omega V) L :=
  isFun_graph (by definable) fun n hn => (th.bound oh tl ol hl).app (each n hn)

/-- In the 4-formula `Fragment` setting, fixing `kRank h h` directly preserves membership
in `KW h h` and commutes with `app (kRank h h)` for EVERY `D ∈ KW h h`, without needing
any upper thin ordinal `L`. -/
theorem fragment_kRank_eval {M q h D : V} (hM : TransSet M) (fq : Fragment M q)
    (hk : kRank h h ∈ M) (fixk : app q (kRank h h) = kRank h h)
    (hD : D ∈ KW h h) :
    app q D ∈ KW h h ∧ app q (app (kRank h h) D) = app (kRank h h) (app q D) := by
  have ho : op D (app (kRank h h) D) ∈ kRank h h :=
    (op_mem_rank (KRel_def h h)).mpr ⟨hD, rfl⟩
  have hoM : op D (app (kRank h h) D) ∈ M := hM _ hk _ ho
  have hi := fq.maps hM hk ho
  rw [fixk, fq.op_map hM hoM, kRank, op_mem_rank (KRel_def h h)] at hi
  exact ⟨hi.1, hi.2⟩

/-- In the 4-formula `Fragment` setting, fixing the single ordinal `kRank h h (D)` forces
`q` to fix the ultrafilter `D ∈ KW h h`. -/
theorem fragment_kRank_fixes_ultra {M q h D : V} (oh : Ord h) (th : Thin h)
    (hM : TransSet M) (fq : Fragment M q)
    (act : Action (succ h) q) (eqh : app q h = h)
    (hk : kRank h h ∈ M) (fixk : app q (kRank h h) = kRank h h)
    (hD : D ∈ KW h h) (fixr : app q (app (kRank h h) D) = app (kRank h h) D) :
    app q D = D := by
  obtain ⟨hqD, heval⟩ := fragment_kRank_eval hM fq hk fixk hD
  have laws := act.moveLaws oh.succ (agree_refl (succ h) q) (self_mem_succ h) eqh hD
  exact fixed_of_rank_eq oh (th.kwf oh) laws hD hqD (heval.symm.trans fixr)

/-- Fixing an `ω`-sequence `r` as a set under a 4-formula `Fragment` fixing `ω` pointwise
fixes every value `app r n` (`n ∈ ω`). -/
theorem fragment_seq_fixes_vals {M q r L : V} (hM : TransSet M) (fq : Fragment M q)
    (hnum : ∀ n, n ∈ omega V → app q n = n)
    (hf : IsFun r (omega V) L) (hr : r ∈ M) (fixr : app q r = r) :
    ∀ n, n ∈ omega V → app q (app r n) = app r n := by
  intro n hn
  have ho : op n (app r n) ∈ r := hf.op_mem.mpr ⟨hn, rfl⟩
  have hoM : op n (app r n) ∈ M := hM _ hr _ ho
  have hi := fq.maps hM hr ho
  rw [fixr, fq.op_map hM hoM, hnum n hn, hf.op_mem] at hi
  exact hi.2

/-- Pointwise fixing of the `ω`-sequence of Ketonen ranks in the 4-formula `Fragment`
setting suffices to produce a passing `LocalGood` candidate moving an ordinal below `δ`. -/
theorem fragment_rank_fixing_gives_candidate {δ h s M q : V}
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h)
    (hM : TransSet M) (fq : Fragment M q)
    (ml : LowerMap (succ h) (localRecord (succ h)) q) (eqh : app q h = h)
    (hk : kRank h h ∈ M) (fixk : app q (kRank h h) = kRank h h)
    (fix_ranks : ∀ n, n ∈ omega V →
      app q (app (kRank h h) (app s n)) = app (kRank h h) (app s n))
    (hmoved : ∃ x, x ∈ δ ∧ app q x ≠ x) :
    ∃ t, t ∈ testMaps h ∧ LocalGood h t ∧ Pass h s t ∧
      ∃ x, x ∈ δ ∧ app t x ≠ x := by
  let f := graph (arena (succ h)) (app q)
  have d : T₁ (app q) := by definable
  have r : Agree (succ h) q f := fun _ hi => app_graph d hi
  have ht : f ∈ testMaps h := mem_funcs.mpr (isFun_graph d ml.closed)
  have hh := self_mem_succ h
  have live : LocalGood h f := (ml.good oh.succ hh eqh r).toRowGood oh
  have pass : Pass h s f := by
    have st := ml.tests oh.succ r hh ((r h (arena_ord oh.succ hh)).trans eqh)
    intro n hn
    apply st.reject_moved oh (th.kwf oh) (each n hn)
    have ad := arena_ultra oh.succ (oh.succ.mem_subset hh) (each n hn)
    rw [r _ ad]
    exact fragment_kRank_fixes_ultra oh th hM fq ml.toAction eqh hk fixk (each n hn)
      (fix_ranks n hn)
  obtain ⟨x, hx, hne⟩ := hmoved
  have hxh : x ∈ h := oh.mem_trans dh hx
  have moved : app f x ≠ x := by
    rw [r _ (arena_ord oh.succ (oh.succ.mem_trans hh hxh))]
    exact hne
  exact ⟨f, ht, live, pass, x, hx, moved⟩

/-- Theorem A1 (4-Formula `Fragment` Version, pointwise rank-fixing):
In `TwoMaps.lean`'s exact 4-formula setting (without full `V_τ` elementarity),
`TwoMapsFork δ` is already refuted if for every thin `h > δ`, thin `L > h`, and
`ω`-sequence of ordinals `r : ω → L`, there is a 4-formula `Fragment M q` satisfying
the `h`-definable `LowerMap` + `kRank h h` conditions and fixing each ordinal `app r n`
pointwise while moving some ordinal below `δ`. -/
theorem no_fork_and_fragment_pointwise_omega_ord_fixing {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ)
    (rankFix : ∀ h L r : V, Ord h → Thin h → δ ∈ h →
      Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
      ∃ M q : V, TransSet M ∧ Fragment M q ∧
        LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h ∧
        kRank h h ∈ M ∧ app q (kRank h h) = kRank h h ∧
        (∀ n, n ∈ omega V → app q (app r n) = app r n) ∧
        (∃ x, x ∈ δ ∧ app q x ≠ x)) :
    False := by
  apply twoMaps_decomposition od fork
  intro h s oh th dh _ each
  obtain ⟨L, ol, tl, hl⟩ := exists_thin_above oh
  have hf : IsFun (kRankSeq h s) (omega V) L := kRankSeq_isFun_thin oh th ol tl hl each
  obtain ⟨M, q, hM, fq, ml, eqh, hk, fixk, hfixr, hmoved⟩ :=
    rankFix h L (kRankSeq h s) oh th dh ol tl hl hf
  have hfix : ∀ n, n ∈ omega V →
      app q (app (kRank h h) (app s n)) = app (kRank h h) (app s n) := by
    intro n hn
    have h := hfixr n hn
    rwa [app_kRankSeq hn] at h
  exact fragment_rank_fixing_gives_candidate oh th dh each hM fq ml eqh hk fixk hfix hmoved

/-- Theorem A1' (4-Formula `Fragment` Version, single `h`-definable `Control` parameter
plus fixing the `ω`-sequence of ordinals `r : ω → L` as a set):
explicitly exhibits a single `h`-definable parameter `p_h` (containing `kRank h h` and
the `LowerMap` control tables for `succ h`) such that fixing `p_h` and any `ω`-sequence
of ordinals `r : ω → L` via a 4-formula `Fragment` refutes `TwoMapsFork δ`. -/
theorem control_local_rank (h : V) :
    ∃ p : V, ∀ {M q : V}, TransSet M → Fragment M q → p ∈ M → app q p = p →
      LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h ∧
      kRank h h ∈ M ∧ app q (kRank h h) = kRank h h := by
  obtain ⟨p₀, hp₀⟩ := (control_lower (succ h) (localRecord (succ h))).and (control_fixed h)
  refine ⟨op p₀ (kRank h h), ?_⟩
  intro M q hM fq hop fixop
  obtain ⟨hp₀M, hkM⟩ := op_parts hM hop
  obtain ⟨fixp₀, fixk⟩ := fq.op_fixed hM hop fixop
  obtain ⟨ml, eqh⟩ := hp₀ hM fq hp₀M fixp₀
  exact ⟨ml, eqh, hkM, fixk⟩

/-- Single `h`-dependent control parameter encoding `LowerMap (succ h) (localRecord (succ h))`,
fixing `h`, and fixing `kRank h h` (independent of `L`, `r`, or `s`). -/
def localRankParam (h : V) : V := Classical.choose (control_local_rank h)

theorem localRankParam_spec {h M q : V} (hM : TransSet M) (fq : Fragment M q)
    (hpM : localRankParam h ∈ M) (fixp : app q (localRankParam h) = localRankParam h) :
    LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h ∧
      kRank h h ∈ M ∧ app q (kRank h h) = kRank h h :=
  Classical.choose_spec (control_local_rank h) hM fq hpM fixp

/-- Theorem A1' (4-Formula `Fragment` Version, fixing ONLY the single `h`-dependent
parameter `localRankParam h` plus any `ω`-sequence of ordinals `r : ω → L` as a set —
NO quantification over arbitrary sets `p` or ultrafilter lists `s`!): -/
theorem no_fork_and_fragment_omega_ord_fixing {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ)
    (ordSeqFix : ∀ h L r : V, Ord h → Thin h → δ ∈ h →
      Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
      ∃ M q : V, TransSet M ∧ Fragment M q ∧
        localRankParam h ∈ M ∧ app q (localRankParam h) = localRankParam h ∧
        r ∈ M ∧ app q r = r ∧
        (∃ x, x ∈ δ ∧ app q x ≠ x)) :
    False := by
  apply no_fork_and_fragment_pointwise_omega_ord_fixing od fork
  intro h L r oh th dh ol tl hl hf
  obtain ⟨M, q, hM, fq, hpM, fixp, hrM, fixr, hmoved⟩ :=
    ordSeqFix h L r oh th dh ol tl hl hf
  obtain ⟨ml, eqh, hkM, fixk⟩ := localRankParam_spec hM fq hpM fixp
  exact ⟨M, q, hM, fq, ml, eqh, hkM, fixk,
    fragment_seq_fixes_vals hM fq ml.num hf hrM fixr, hmoved⟩

/-- Theorem A1'' (4-Formula `Fragment` Version, fixing ONLY `localRankParam h` and
pointwise fixing each ordinal `app r n` for `n ∈ ω`, without even requiring `r ∈ M`): -/
theorem no_fork_and_fragment_param_pointwise_omega_ord_fixing {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ)
    (ordSeqFix : ∀ h L r : V, Ord h → Thin h → δ ∈ h →
      Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
      ∃ M q : V, TransSet M ∧ Fragment M q ∧
        localRankParam h ∈ M ∧ app q (localRankParam h) = localRankParam h ∧
        (∀ n, n ∈ omega V → app q (app r n) = app r n) ∧
        (∃ x, x ∈ δ ∧ app q x ≠ x)) :
    False := by
  apply no_fork_and_fragment_pointwise_omega_ord_fixing od fork
  intro h L r oh th dh ol tl hl hf
  obtain ⟨M, q, hM, fq, hpM, fixp, hfixr, hmoved⟩ :=
    ordSeqFix h L r oh th dh ol tl hl hf
  obtain ⟨ml, eqh, hkM, fixk⟩ := localRankParam_spec hM fq hpM fixp
  exact ⟨M, q, hM, fq, ml, eqh, hkM, fixk, hfixr, hmoved⟩

/-! ## Section 5: Pure `Elementary M q` Version (Zero `Control` Tables!) -/

section ElementaryAbsoluteness

open Formula
local infixr:35 " ⋀ " => Formula.and
local infixr:32 " ⇒ " => Formula.imp
local infix:31 " ⇔ " => Formula.equiv

private abbrev s2 {α : Type} (i : α) := some (some i)
private abbrev s3 {α : Type} (i : α) := some (s2 i)

/-- A 3-element environment `v0, v1, v2 : Fin 3 → V`. -/
private def env3 (a b c : V) : Fin 3 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem env3_in {M a b c : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
    ∀ i : Fin 3, env3 a b c i ∈ M := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact ha
  | 1, _ => exact hb
  | 2, _ => exact hc

/-- A 4-element environment `Fin 4 → V`. -/
private def env4 (a b c d : V) : Fin 4 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private theorem env4_in {M a b c d : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    ∀ i : Fin 4, env4 a b c d i ∈ M := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact ha
  | 1, _ => exact hb
  | 2, _ => exact hc
  | 3, _ => exact hd

private theorem sat_subsetF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x y : α}
    (hx : v x ∈ M) : (Test.subsetF x y).sat M v ↔ v x ⊆ v y := by
  simp only [Test.subsetF, Formula.sat, Formula.sat_imp, extendEnv]
  exact ⟨fun h z hz => h z (hM _ hx z hz) hz, fun h z _ hz => h z hz⟩

private theorem sat_transF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x : α}
    (hx : v x ∈ M) : (Test.transF x).sat M v ↔ TransSet (v x) := by
  simp only [Test.transF, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h y hy
    have hyM := hM _ hx y hy
    exact (sat_subsetF hM (v := extendEnv v y) (x := none) (y := some x) hyM).mp (h y hyM hy)
  · intro h y hyM hy
    exact (sat_subsetF hM (v := extendEnv v y) (x := none) (y := some x) hyM).mpr (h y hy)

private theorem sat_ordinalF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x : α}
    (hx : v x ∈ M) : (Test.ordinalF x).sat M v ↔ Ord (v x) := by
  simp only [Test.ordinalF, Formula.sat, Formula.sat_imp, sat_transF hM hx, extendEnv, Ord]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    have hyM := hM _ hx y hy
    exact (sat_transF hM (v := extendEnv v y) (x := none) hyM).mp (h y hyM hy)
  · intro h y hyM hy
    exact (sat_transF hM (v := extendEnv v y) (x := none) hyM).mpr (h y hy)

private theorem sat_pairF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x y z : α}
    (hx : v x ∈ M) (hy : v y ∈ M) (hz : v z ∈ M) :
    (Test.pairF x y z).sat M v ↔ v z = up (v x) (v y) := by
  simp only [Test.pairF, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext
    intro w
    rw [mem_up]
    by_cases hw : w ∈ M
    · exact h w hw
    · exact ⟨fun h' => (hw (hM _ hz w h')).elim,
        fun h' => h'.elim (fun e => (hw (e ▸ hx)).elim) (fun e => (hw (e ▸ hy)).elim)⟩
  · rintro he w _
    rw [he, mem_up]

private theorem sat_orderedF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x y z : α}
    (hx : v x ∈ M) (hy : v y ∈ M) (hz : v z ∈ M) :
    (Test.orderedF x y z).sat M v ↔ v z = op (v x) (v y) := by
  simp only [Test.orderedF, sat_ex, Formula.sat]
  constructor
  · rintro ⟨u, huM, w, hwM, h1, h2, h3⟩
    have e1 := (sat_pairF hM (v := extendEnv (extendEnv v u) w)
      (x := s2 x) (y := s2 x) (z := some none) hx hx huM).mp h1
    have e2 := (sat_pairF hM (v := extendEnv (extendEnv v u) w)
      (x := s2 x) (y := s2 y) (z := none) hx hy hwM).mp h2
    have e3 := (sat_pairF hM (v := extendEnv (extendEnv v u) w)
      (x := some none) (y := none) (z := s2 z) huM hwM hz).mp h3
    simp only [extendEnv] at e1 e2 e3
    rw [e3, e1, e2, op]
  · intro he
    have huM : up (v x) (v x) ∈ M :=
      hM _ hz _ (he.symm ▸ mem_up.mpr (.inl rfl))
    have hwM : up (v x) (v y) ∈ M :=
      hM _ hz _ (he.symm ▸ mem_up.mpr (.inr rfl))
    refine ⟨up (v x) (v x), huM, up (v x) (v y), hwM, ?_, ?_, ?_⟩
    · exact (sat_pairF hM (v := extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y)))
        (x := s2 x) (y := s2 x) (z := some none) hx hx huM).mpr rfl
    · exact (sat_pairF hM (v := extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y)))
        (x := s2 x) (y := s2 y) (z := none) hx hy hwM).mpr rfl
    · exact (sat_pairF hM (v := extendEnv (extendEnv v (up (v x) (v x))) (up (v x) (v y)))
        (x := some none) (y := none) (z := s2 z) huM hwM hz).mpr he

private theorem sat_valueF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {f x y : α}
    (hf : v f ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (Test.valueF f x y).sat M v ↔ op (v x) (v y) ∈ v f := by
  simp only [Test.valueF, sat_ex, Formula.sat, extendEnv]
  constructor
  · rintro ⟨w, hwM, hwf, he⟩
    have e := (sat_orderedF hM (v := extendEnv v w) (x := some x) (y := some y) (z := none)
      hx hy hwM).mp he
    simp only [extendEnv] at e
    exact e ▸ hwf
  · intro hop
    have hwM := hM _ hf _ hop
    refine ⟨op (v x) (v y), hwM, hop, ?_⟩
    exact (sat_orderedF hM (v := extendEnv v (op (v x) (v y)))
      (x := some x) (y := some y) (z := none) hx hy hwM).mpr rfl

private def emptyF {α : Type} (x : α) : Formula α :=
  all (mem none (some x)).neg

private theorem sat_emptyF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x : α}
    (hx : v x ∈ M) : (emptyF x).sat M v ↔ v x = ∅ := by
  simp only [emptyF, Formula.sat, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    exact ⟨fun hz => (h z (hM _ hx z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
  · intro he z _ hz
    exact not_mem_empty z (he ▸ hz)

private def succEqF {α : Type} (a b : α) : Formula α :=
  all (mem none (some a) ⇔ (mem none (some b)).or (eq none (some b)))

private theorem sat_succEqF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {a b : α}
    (ha : v a ∈ M) (hb : v b ∈ M) : (succEqF a b).sat M v ↔ v a = succ (v b) := by
  simp only [succEqF, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_succ]
    by_cases hz : z ∈ M
    · exact h z hz
    · exact ⟨fun h' => (hz (hM _ ha z h')).elim,
        fun h' => h'.elim (fun h1 => (hz (hM _ hb z h1)).elim) (fun e => (hz (e ▸ hb)).elim)⟩
  · intro he z _
    rw [he, mem_succ]

private def capEqF {α : Type} (c a b : α) : Formula α :=
  all (mem none (some c) ⇔ (mem none (some a) ⋀ mem none (some b)))

private theorem sat_capEqF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {c a b : α}
    (hc : v c ∈ M) (ha : v a ∈ M) : (capEqF c a b).sat M v ↔ v c = cap (v a) (v b) := by
  simp only [capEqF, Formula.sat, Formula.sat_equiv, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_cap]
    by_cases hz : z ∈ M
    · exact h z hz
    · exact ⟨fun h' => (hz (hM _ hc z h')).elim, fun h' => (hz (hM _ ha z h'.1)).elim⟩
  · intro he z _
    rw [he, mem_cap]

private def diffEqF {α : Type} (d a b : α) : Formula α :=
  all (mem none (some d) ⇔ (mem none (some a) ⋀ (mem none (some b)).neg))

private theorem sat_diffEqF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {d a b : α}
    (hd : v d ∈ M) (ha : v a ∈ M) : (diffEqF d a b).sat M v ↔ v d = diff (v a) (v b) := by
  simp only [diffEqF, Formula.sat, Formula.sat_equiv, extendEnv]
  constructor
  · intro h
    apply ext
    intro z
    rw [mem_diff]
    by_cases hz : z ∈ M
    · exact h z hz
    · exact ⟨fun h' => (hz (hM _ hd z h')).elim, fun h' => (hz (hM _ ha z h'.1)).elim⟩
  · intro he z _
    rw [he, mem_diff]

private def uniqValF {α : Type} (f x y : α) : Formula α :=
  all (Test.valueF (some f) (some x) none ⇔ eq none (some y))

private theorem sat_uniqValF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {f x y : α}
    (hf : v f ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (uniqValF f x y).sat M v ↔ ∀ z : V, op (v x) z ∈ v f ↔ z = v y := by
  simp only [uniqValF, Formula.sat, Formula.sat_equiv, extendEnv]
  constructor
  · intro h z
    by_cases hz : z ∈ M
    · exact (sat_valueF hM (v := extendEnv v z) (f := some f) (x := some x) (y := none)
        hf hx hz).symm.trans (h z hz)
    · exact ⟨fun hop => (hz (op_parts hM (hM _ hf _ hop)).2).elim,
        fun e => (hz (e.symm ▸ hy)).elim⟩
  · intro h z hz
    exact (sat_valueF hM (v := extendEnv v z) (f := some f) (x := some x) (y := none)
      hf hx hz).trans (h z)

private def appEqF {α : Type} (f x y : α) : Formula α :=
  (uniqValF f x y).or ((ex (uniqValF (some f) (some x) none)).neg ⋀ emptyF y)

private theorem app_mem_of_trans {M f x : V} (hM : TransSet M) (he : (∅ : V) ∈ M)
    (hf : f ∈ M) : app f x ∈ M := by
  unfold app desc
  by_cases h : ∃ y : V, ∀ z : V, op x z ∈ f ↔ z = y
  · rw [dif_pos h]
    have hmem : op x (Classical.choose h) ∈ f := (Classical.choose_spec h _).mpr rfl
    exact (op_parts hM (hM _ hf _ hmem)).2
  · rw [dif_neg h]
    exact he

private theorem sat_appEqF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {f x y : α}
    (hf : v f ∈ M) (hx : v x ∈ M) (hy : v y ∈ M) :
    (appEqF f x y).sat M v ↔ v y = app (v f) (v x) := by
  simp only [appEqF, Formula.sat_or, Formula.sat, sat_ex,
    sat_uniqValF hM hf hx hy, sat_emptyF hM hy]
  have hex : (∃ w, w ∈ M ∧ (uniqValF (some f) (some x) none).sat M (extendEnv v w)) ↔
      ∃ w : V, ∀ z : V, op (v x) z ∈ v f ↔ z = w := by
    constructor
    · rintro ⟨w, hwM, hw⟩
      exact ⟨w, (sat_uniqValF hM (v := extendEnv v w) (f := some f) (x := some x) (y := none)
        hf hx hwM).mp hw⟩
    · rintro ⟨w, hw⟩
      have hwM : w ∈ M := (op_parts hM (hM _ hf _ ((hw w).mpr rfl))).2
      exact ⟨w, hwM, (sat_uniqValF hM (v := extendEnv v w) (f := some f) (x := some x) (y := none)
        hf hx hwM).mpr hw⟩
  rw [hex]
  unfold app desc
  by_cases h : ∃ w : V, ∀ z : V, op (v x) z ∈ v f ↔ z = w
  · rw [dif_pos h]
    have hs := Classical.choose_spec h
    constructor
    · rintro (hu | ⟨hn, _⟩)
      · exact ((hu _).mp ((hs _).mpr rfl)).symm
      · exact (hn h).elim
    · intro e
      left
      intro z
      rw [e]
      exact hs z
  · rw [dif_neg h]
    constructor
    · rintro (hu | ⟨_, he⟩)
      · exact (h ⟨v y, hu⟩).elim
      · exact he
    · intro e
      exact .inr ⟨h, e⟩

private def isFunF {α : Type} (f a b : α) : Formula α :=
  all (mem none (some f) ⇒
    ex (ex (mem (some none) (s3 a) ⋀ mem none (s3 b) ⋀
      Test.orderedF (some none) none (s2 none)))) ⋀
  all (mem none (some a) ⇒
    ex (mem none (s2 b) ⋀ uniqValF (s2 f) (some none) none))

private theorem sat_isFunF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {f a b : α}
    (hf : v f ∈ M) (ha : v a ∈ M) (hb : v b ∈ M) :
    (isFunF f a b).sat M v ↔ IsFun (v f) (v a) (v b) := by
  simp only [isFunF, Formula.sat, Formula.sat_imp, sat_ex, extendEnv, s2, s3]
  constructor
  · rintro ⟨h1, h2⟩
    have E : ∀ x, x ∈ v a → app (v f) x ∈ v b ∧ ∀ z, op x z ∈ v f ↔ z = app (v f) x := by
      intro x hx
      have hxM := hM _ ha x hx
      obtain ⟨y, hyM, hyb, hu⟩ := h2 x hxM hx
      have hu' := (sat_uniqValF hM (v := extendEnv (extendEnv v x) y)
        (f := s2 f) (x := some none) (y := none) hf hxM hyM).mp hu
      simp only [extendEnv] at hu'
      have eq : app (v f) x = y := desc_eq ((hu' y).mpr rfl) fun _ h => (hu' _).mp h
      rw [eq]
      exact ⟨hyb, hu'⟩
    refine ⟨ext fun z => ?_, fun x hx => (E x hx).1⟩
    rw [mem_graph (by definable)]
    constructor
    · intro hz
      have hzM := hM _ hf z hz
      obtain ⟨x, hxM, y, hyM, hxa, _, hop⟩ := h1 z hzM hz
      have e := (sat_orderedF hM (v := extendEnv (extendEnv (extendEnv v z) x) y)
        (x := some none) (y := none) (z := s2 none) hxM hyM hzM).mp hop
      simp only [extendEnv] at e
      exact ⟨x, hxa, e.trans (congrArg (op x) (((E x hxa).2 y).mp (e ▸ hz)))⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((E x hx).2 _).mpr rfl
  · intro hfun
    constructor
    · intro z hzM hz
      obtain ⟨x, hxa, eq⟩ := hfun.mem.mp hz
      have hxM := hM _ ha x hxa
      have hyM := hM _ hb _ (hfun.app hxa)
      refine ⟨x, hxM, app (v f) x, hyM, hxa, hfun.app hxa, ?_⟩
      exact (sat_orderedF hM (v := extendEnv (extendEnv (extendEnv v z) x) (app (v f) x))
        (x := some none) (y := none) (z := s2 none) hxM hyM hzM).mpr eq
    · intro x hxM hxa
      have hyM := hM _ hb _ (hfun.app hxa)
      refine ⟨app (v f) x, hyM, hfun.app hxa, ?_⟩
      refine (sat_uniqValF hM (v := extendEnv (extendEnv v x) (app (v f) x))
        (f := s2 f) (x := some none) (y := none) hf hxM hyM).mpr ?_
      intro z
      exact hfun.op_mem.trans (and_iff_right hxa)

private def lessEqF {α : Type} (l a f g : α) : Formula α :=
  all (mem none (some l) ⇔ (mem none (some a) ⋀
    ex (ex (appEqF (s3 f) (s2 none) (some none) ⋀
      appEqF (s3 g) (s2 none) none ⋀ mem (some none) none))))

private theorem sat_lessEqF {α : Type} {M : V} (hM : TransSet M) (he : (∅ : V) ∈ M)
    {v : α → V} {l a f g : α}
    (hl : v l ∈ M) (ha : v a ∈ M) (hf : v f ∈ M) (hg : v g ∈ M) :
    (lessEqF l a f g).sat M v ↔ v l = less (v a) (v f) (v g) := by
  simp only [lessEqF, Formula.sat, Formula.sat_equiv, sat_ex, extendEnv]
  have aux : ∀ x, x ∈ M →
      ((∃ u, u ∈ M ∧ ∃ w, w ∈ M ∧
        (appEqF (s3 f) (s2 none) (some none)).sat M (extendEnv (extendEnv (extendEnv v x) u) w) ∧
        (appEqF (s3 g) (s2 none) none).sat M (extendEnv (extendEnv (extendEnv v x) u) w) ∧
        u ∈ w) ↔ app (v f) x ∈ app (v g) x) := by
    intro x hxM
    constructor
    · rintro ⟨u, huM, w, hwM, h1, h2, huw⟩
      have e1 := (sat_appEqF hM (v := extendEnv (extendEnv (extendEnv v x) u) w)
        (f := s3 f) (x := s2 none) (y := some none) hf hxM huM).mp h1
      have e2 := (sat_appEqF hM (v := extendEnv (extendEnv (extendEnv v x) u) w)
        (f := s3 g) (x := s2 none) (y := none) hg hxM hwM).mp h2
      simp only [extendEnv] at e1 e2
      rwa [← e1, ← e2]
    · intro hlt
      have huM := app_mem_of_trans hM he hf (x := x)
      have hwM := app_mem_of_trans hM he hg (x := x)
      refine ⟨app (v f) x, huM, app (v g) x, hwM, ?_, ?_, hlt⟩
      · exact (sat_appEqF hM (v := extendEnv (extendEnv (extendEnv v x) (app (v f) x)) (app (v g) x))
          (f := s3 f) (x := s2 none) (y := some none) hf hxM huM).mpr rfl
      · exact (sat_appEqF hM (v := extendEnv (extendEnv (extendEnv v x) (app (v f) x)) (app (v g) x))
          (f := s3 g) (x := s2 none) (y := none) hg hxM hwM).mpr rfl
  constructor
  · intro h
    apply ext
    intro x
    rw [mem_less]
    by_cases hx : x ∈ M
    · exact (h x hx).trans (and_congr_right fun _ => aux x hx)
    · exact ⟨fun h' => (hx (hM _ hl x h')).elim, fun h' => (hx (hM _ ha x h'.1)).elim⟩
  · intro heq x hxM
    rw [heq, mem_less]
    exact and_congr_right fun _ => (aux x hxM).symm

private def zeroOrSuccF {α : Type} (x : α) : Formula α :=
  (emptyF x).or (ex (mem none (some x) ⋀ succEqF (some x) none))

private def finiteOrdF {α : Type} (x : α) : Formula α :=
  Test.ordinalF x ⋀ zeroOrSuccF x ⋀ all (mem none (some x) ⇒ zeroOrSuccF none)

private theorem sat_zeroOrSuccF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x : α}
    (hx : v x ∈ M) :
    (zeroOrSuccF x).sat M v ↔ v x = ∅ ∨ ∃ y, y ∈ v x ∧ v x = succ y := by
  simp only [zeroOrSuccF, Formula.sat_or, sat_emptyF hM hx, sat_ex, Formula.sat, extendEnv]
  apply or_congr_right
  constructor
  · rintro ⟨y, hyM, hyx, hs⟩
    have e := (sat_succEqF hM (v := extendEnv v y) (a := some x) (b := none) hx hyM).mp hs
    exact ⟨y, hyx, e⟩
  · rintro ⟨y, hyx, e⟩
    have hyM := hM _ hx y hyx
    refine ⟨y, hyM, hyx, ?_⟩
    exact (sat_succEqF hM (v := extendEnv v y) (a := some x) (b := none) hx hyM).mpr e

private theorem sat_finiteOrdF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {x : α}
    (hx : v x ∈ M) :
    (finiteOrdF x).sat M v ↔ v x ∈ omega V := by
  simp only [finiteOrdF, Formula.sat, Formula.sat_imp, sat_ordinalF hM hx,
    sat_zeroOrSuccF hM hx, extendEnv]
  constructor
  · rintro ⟨ox, htop, hbelow⟩
    apply Classical.byContradiction
    intro hnot
    rcases ox.trichotomy ord_omega with hlt | heq | hgt
    · exact hnot hlt
    · rcases htop with h0 | ⟨y, hy, hsy⟩
      · exact not_mem_empty ∅ (h0 ▸ heq ▸ empty_mem_omega)
      · have hyw : y ∈ omega V := heq ▸ hy
        have hsw : succ y ∈ omega V := succ_mem_omega hyw
        rw [← hsy, heq] at hsw
        exact mem_not_self (omega V) hsw
    · have hwM : omega V ∈ M := hM _ hx _ hgt
      have hzs := (sat_zeroOrSuccF hM (v := extendEnv v (omega V)) (x := none) hwM).mp
        (hbelow (omega V) hwM hgt)
      simp only [extendEnv] at hzs
      rcases hzs with h0 | ⟨y, hy, hsy⟩
      · exact not_mem_empty ∅ (h0 ▸ empty_mem_omega)
      · have hsw : succ y ∈ omega V := succ_mem_omega hy
        rw [← hsy] at hsw
        exact mem_not_self (omega V) hsw
  · intro hxw
    have zos : ∀ u, u ∈ omega V → u = ∅ ∨ ∃ y, y ∈ u ∧ u = succ y := by
      intro u hu
      rcases omega_zero_or_succ hu with rfl | ⟨y, _, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨y, self_mem_succ y, rfl⟩
    refine ⟨ord_of_mem_omega hxw, zos _ hxw, ?_⟩
    intro z hzM hzx
    exact (sat_zeroOrSuccF hM (v := extendEnv v z) (x := none) hzM).mpr
      (zos z (ord_omega.mem_trans hxw hzx))

private theorem elem_subset {M q x y : V} (hM : TransSet M) (ej : Elementary M q)
    (hx : x ∈ M) (hy : y ∈ M) : x ⊆ y ↔ app q x ⊆ app q y := by
  have h1 := sat_subsetF hM (v := env2 x y) (x := true) (y := false) hx
  have h2 := sat_subsetF hM (v := fun i => app q (env2 x y i)) (x := true) (y := false)
    (ej.1.app hx)
  exact h1.symm.trans ((ej.2 (Test.subsetF true false) (env2 x y) (env2_in hx hy)).trans h2)

private theorem elem_empty {M q : V} (hM : TransSet M) (ej : Elementary M q)
    (he : (∅ : V) ∈ M) : app q ∅ = ∅ := by
  have h1 := (sat_emptyF hM (v := fun _ : Unit => (∅ : V)) (x := ()) he).mpr rfl
  have h2 := (ej.2 (emptyF ()) (fun _ => ∅) (fun _ => he)).mp h1
  exact (sat_emptyF hM (v := fun _ : Unit => app q ∅) (x := ()) (ej.1.app he)).mp h2

private theorem elem_succ {M q x : V} (hM : TransSet M) (ej : Elementary M q)
    (hx : x ∈ M) (hsx : succ x ∈ M) : app q (succ x) = succ (app q x) := by
  have h1 := (sat_succEqF hM (v := env2 (succ x) x) (a := true) (b := false) hsx hx).mpr rfl
  have h2 := (ej.2 (succEqF true false) (env2 (succ x) x) (env2_in hsx hx)).mp h1
  exact (sat_succEqF hM (v := fun i => app q (env2 (succ x) x i)) (a := true) (b := false)
    (ej.1.app hsx) (ej.1.app hx)).mp h2

private theorem elem_cap {M q x y : V} (hM : TransSet M) (ej : Elementary M q)
    (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app q (cap x y) = cap (app q x) (app q y) := by
  have h1 := (sat_capEqF hM (v := env3 (cap x y) x y) (c := 0) (a := 1) (b := 2) hc hx).mpr rfl
  have h2 := (ej.2 (capEqF (0 : Fin 3) 1 2) (env3 (cap x y) x y) (env3_in hc hx hy)).mp h1
  exact (sat_capEqF hM (v := fun i => app q (env3 (cap x y) x y i)) (c := 0) (a := 1) (b := 2)
    (ej.1.app hc) (ej.1.app hx)).mp h2

private theorem elem_diff {M q x y : V} (hM : TransSet M) (ej : Elementary M q)
    (hx : x ∈ M) (hy : y ∈ M) (hd : diff x y ∈ M) :
    app q (diff x y) = diff (app q x) (app q y) := by
  have h1 := (sat_diffEqF hM (v := env3 (diff x y) x y) (d := 0) (a := 1) (b := 2) hd hx).mpr rfl
  have h2 := (ej.2 (diffEqF (0 : Fin 3) 1 2) (env3 (diff x y) x y) (env3_in hd hx hy)).mp h1
  exact (sat_diffEqF hM (v := fun i => app q (env3 (diff x y) x y i)) (d := 0) (a := 1) (b := 2)
    (ej.1.app hd) (ej.1.app hx)).mp h2

private theorem elem_app {M q f x : V} (hM : TransSet M) (ej : Elementary M q)
    (he : (∅ : V) ∈ M) (hf : f ∈ M) (hx : x ∈ M) :
    app q (app f x) = app (app q f) (app q x) := by
  have hy : app f x ∈ M := app_mem_of_trans hM he hf
  have h1 := (sat_appEqF hM (v := env3 f x (app f x)) (f := 0) (x := 1) (y := 2) hf hx hy).mpr rfl
  have h2 := (ej.2 (appEqF (0 : Fin 3) 1 2) (env3 f x (app f x)) (env3_in hf hx hy)).mp h1
  exact (sat_appEqF hM (v := fun i => app q (env3 f x (app f x) i)) (f := 0) (x := 1) (y := 2)
    (ej.1.app hf) (ej.1.app hx) (ej.1.app hy)).mp h2

private theorem elem_isFun {M q f a b : V} (hM : TransSet M) (ej : Elementary M q)
    (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app q f) (app q a) (app q b) := by
  have h1 := sat_isFunF hM (v := env3 f a b) (f := 0) (a := 1) (b := 2) hf ha hb
  have h2 := sat_isFunF hM (v := fun i => app q (env3 f a b i)) (f := 0) (a := 1) (b := 2)
    (ej.1.app hf) (ej.1.app ha) (ej.1.app hb)
  exact h1.symm.trans ((ej.2 (isFunF (0 : Fin 3) 1 2) (env3 f a b) (env3_in hf ha hb)).trans h2)

private theorem elem_less {M q a f g : V} (hM : TransSet M) (ej : Elementary M q)
    (he : (∅ : V) ∈ M) (ha : a ∈ M) (hf : f ∈ M) (hg : g ∈ M) (hl : less a f g ∈ M) :
    app q (less a f g) = less (app q a) (app q f) (app q g) := by
  have h1 := (sat_lessEqF hM he (v := env4 (less a f g) a f g)
    (l := 0) (a := 1) (f := 2) (g := 3) hl ha hf hg).mpr rfl
  have h2 := (ej.2 (lessEqF (0 : Fin 4) 1 2 3) (env4 (less a f g) a f g)
    (env4_in hl ha hf hg)).mp h1
  exact (sat_lessEqF hM he (v := fun i => app q (env4 (less a f g) a f g i))
    (l := 0) (a := 1) (f := 2) (g := 3)
    (ej.1.app hl) (ej.1.app ha) (ej.1.app hf) (ej.1.app hg)).mp h2

private theorem elem_omega {M q : V} (hM : TransSet M) (ej : Elementary M q)
    (hw : omega V ∈ M) :
    (∀ n, n ∈ omega V → app q n = n) ∧ app q (omega V) = omega V := by
  have hnum : ∀ n, n ∈ omega V → app q n = n := by
    apply omega_fixed (by definable)
    · exact elem_empty hM ej (hM _ hw _ empty_mem_omega)
    · intro n hn
      exact elem_succ hM ej (hM _ hw _ hn) (hM _ hw _ (succ_mem_omega hn))
  refine ⟨hnum, ?_⟩
  have fq := ej.fragment hM
  apply ext
  intro x
  constructor
  · intro hx
    have hxM : x ∈ M := hM _ (ej.1.app hw) x hx
    let φ : Formula Unit := all (mem none (some ()) ⇒ finiteOrdF none)
    have hall : φ.sat M (fun _ => omega V) := by
      simp only [φ, Formula.sat, Formula.sat_imp, extendEnv]
      intro z hzM hzw
      exact (sat_finiteOrdF hM (v := extendEnv (fun _ : Unit => omega V) z) (x := none) hzM).mpr hzw
    have hall' := (ej.2 φ (fun _ => omega V) (fun _ => hw)).mp hall
    simp only [φ, Formula.sat, Formula.sat_imp, extendEnv] at hall'
    exact (sat_finiteOrdF hM (v := extendEnv (fun _ : Unit => app q (omega V)) x) (x := none) hxM).mp
      (hall' x hxM hx)
  · intro hxw
    rw [← hnum x hxw]
    exact fq.maps hM hw hxw

private theorem elem_pow_closed {M q a : V} (hM : TransSet M) (ej : Elementary M q)
    (ha : a ∈ M) (hpa : pow a ∈ M) (hsub : pow (app q a) ⊆ M) :
    app q (pow a) = pow (app q a) := by
  let φ : Formula Bool := all (mem none (some true) ⇔ Test.subsetF none (some false))
  have h1 : φ.sat M (env2 (pow a) a) := by
    intro z hzM
    simp only [Formula.sat_equiv, Formula.sat, extendEnv, env2, mem_pow]
    exact (sat_subsetF hM (v := extendEnv (env2 (pow a) a) z) (x := none) (y := some false) hzM).symm
  have h2 := (ej.2 φ (env2 (pow a) a) (env2_in hpa ha)).mp h1
  apply ext
  intro z
  rw [mem_pow]
  by_cases hzM : z ∈ M
  · have h3 := h2 z hzM
    simp only [Formula.sat_equiv, Formula.sat, extendEnv, env2] at h3
    exact h3.trans (sat_subsetF hM (v := extendEnv (fun i => app q (env2 (pow a) a i)) z)
      (x := none) (y := some false) hzM)
  · exact ⟨fun hz => (hzM (hM _ (ej.1.app hpa) z hz)).elim,
      fun hz => (hzM (hsub z (mem_pow.mpr hz))).elim⟩

private def inDomF {α : Type} (k D : α) : Formula α :=
  ex (Test.valueF (some k) (some D) none)

private theorem sat_inDomF {α : Type} {M : V} (hM : TransSet M) {v : α → V} {k D : α}
    (hk : v k ∈ M) (hD : v D ∈ M) :
    (inDomF k D).sat M v ↔ ∃ y : V, op (v D) y ∈ v k := by
  simp only [inDomF, sat_ex]
  constructor
  · rintro ⟨y, hyM, h⟩
    exact ⟨y, (sat_valueF hM (v := extendEnv v y) (f := some k) (x := some D) (y := none)
      hk hD hyM).mp h⟩
  · rintro ⟨y, hop⟩
    have hyM := (op_parts hM (hM _ hk _ hop)).2
    exact ⟨y, hyM, (sat_valueF hM (v := extendEnv v y) (f := some k) (x := some D) (y := none)
      hk hD hyM).mpr hop⟩

/-- The `h`-definable table `k ↦ kRank k k` for `k ≤ h`. -/
def kRankTable (h : V) : V :=
  graph (succ h) (fun k => kRank k k)

/-- Any `Elementary M q` on a transitive set `M` fixing the four `h`-definable sets
`h`, `arena (succ h)`, `localRecord (succ h)`, and `kRankTable h` automatically
satisfies `LowerMap (succ h) (localRecord (succ h)) q` and fixes `kRank h h` —
with ZERO `Control` tables. -/
theorem elementary_gives_lowerMap_and_kRank {h M q : V} (oh : Ord h)
    (hM : TransSet M) (ej : Elementary M q)
    (hhM : h ∈ M) (haM : arena (succ h) ∈ M)
    (hGM : localRecord (succ h) ∈ M) (hKM : kRankTable h ∈ M)
    (fixh : app q h = h) (fixa : app q (arena (succ h)) = arena (succ h))
    (fixG : app q (localRecord (succ h)) = localRecord (succ h))
    (fixK : app q (kRankTable h) = kRankTable h) :
    LowerMap (succ h) (localRecord (succ h)) q ∧
      kRank h h ∈ M ∧ app q (kRank h h) = kRank h h := by
  let θ := succ h
  have ot : Ord θ := oh.succ
  have fq : Fragment M q := ej.fragment hM
  have har_sub : arena θ ⊆ M := hM _ haM
  have hθ_ar : θ ∈ arena θ := arena_sub ot (fun _ hx => hx)
  have hθM : θ ∈ M := har_sub _ hθ_ar
  have fixθ : app q θ = θ := by
    change app q (succ h) = succ h
    rw [elem_succ hM ej hhM hθM, fixh]
  have hw_ar : omega V ∈ arena θ :=
    arena_shelf ot _ ((trans_base ot).pow_trans.raise _
      (mem_pow.mpr fun _ hx => mem_bin.mpr (.inr hx)))
  have hwM : omega V ∈ M := har_sub _ hw_ar
  obtain ⟨hnum, fixw⟩ := elem_omega hM ej hwM
  have heM : (∅ : V) ∈ M := hM _ hwM _ empty_mem_omega
  have hord : ∀ x, x ∈ θ → app q x ∈ θ := by
    intro x hx
    have hm := fq.maps hM hθM hx
    rwa [fixθ] at hm
  have hclosed : ∀ x, x ∈ arena θ → app q x ∈ arena θ := by
    intro x hx
    have hm := fq.maps hM haM hx
    rwa [fixa] at hm
  have hsub_ar : ∀ x, x ∈ arena θ → ∀ y, y ⊆ x → y ∈ arena θ := by
    intro x hx y hyx
    exact mem_pow.mpr fun z hz => mem_pow.mp hx z (hyx z hz)
  have hkr_map : ∀ k, k ∈ θ → kRank k k ∈ M ∧ app q (kRank k k) = kRank (app q k) (app q k) := by
    intro k hk
    have dK : T₁ (fun u : V => kRank u u) := by definable
    have ho : op k (kRank k k) ∈ kRankTable h := (op_mem_graph dK).mpr ⟨hk, rfl⟩
    have hoM := hM _ hKM _ ho
    have hkM : kRank k k ∈ M := (op_parts hM hoM).2
    have hi := fq.maps hM hKM ho
    rw [fixK, fq.op_map hM hoM, kRankTable, op_mem_graph dK] at hi
    exact ⟨hkM, hi.2⟩
  have hpow2 : ∀ k, k ∈ θ → pow (pow k) ∈ M ∧ app q (pow (pow k)) = pow (pow (app q k)) := by
    intro k hk
    have hk' : app q k ∈ θ := hord k hk
    have hkM : k ∈ M := har_sub _ (arena_ord ot hk)
    have hpk_ar : pow k ∈ arena θ :=
      arena_shelf ot _ (mem_pow.mpr fun z hz =>
        mem_pow.mpr fun w hw => mem_bin.mpr (.inl (ot.mem_trans hk (mem_pow.mp hz w hw))))
    have hpkM : pow k ∈ M := har_sub _ hpk_ar
    have hpq_sub : pow (app q k) ⊆ M := fun z hz =>
      har_sub _ (arena_sub_ord ot hk' (mem_pow.mp hz))
    have eq1 : app q (pow k) = pow (app q k) := elem_pow_closed hM ej hkM hpkM hpq_sub
    have hppk_ar : pow (pow k) ∈ arena θ :=
      sub_shelf_arena ot (pow2_shelf (ot.mem_subset hk))
    have hppkM : pow (pow k) ∈ M := har_sub _ hppk_ar
    have hppq_sub : pow (pow (app q k)) ⊆ M := fun z hz =>
      har_sub _ (arena_shelf ot _ (pow2_shelf (ot.mem_subset hk') z hz))
    have eq2 : app q (pow (pow k)) = pow (pow (app q k)) := by
      rw [← eq1]
      exact elem_pow_closed hM ej hpkM hppkM (eq1.symm ▸ hppq_sub)
    exact ⟨hppkM, eq2⟩
  have act : Action θ q :=
    { ord := hord
      num := hnum
      closed := hclosed
      mem := fun _ hx _ hy => fq.preserves (har_sub _ hx) (har_sub _ hy)
      sub := fun _ hx _ hy => elem_subset hM ej (har_sub _ hx) (har_sub _ hy)
      cut := fun x hx y hy =>
        elem_cap hM ej (har_sub _ hx) (har_sub _ hy)
          (har_sub _ (hsub_ar x hx (cap x y) fun _ hz => (mem_cap.mp hz).1))
      remove := fun x hx y hy =>
        elem_diff hM ej (har_sub _ hx) (har_sub _ hy)
          (har_sub _ (hsub_ar x hx (diff x y) fun _ hz => (mem_diff.mp hz).1))
      eval := fun _ hx _ hy => elem_app hM ej heM (har_sub _ hx) (har_sub _ hy)
      maps := fun _ hf _ ha _ hb =>
        elem_isFun hM ej (har_sub _ hf) (har_sub _ ha) (har_sub _ hb)
      compare := fun a ha f hf g hg =>
        elem_less hM ej heM (har_sub _ ha) (har_sub _ hf) (har_sub _ hg)
          (har_sub _ (hsub_ar a ha (less a f g) fun _ hz => (mem_less.mp hz).1))
      kw := fun k hk D hD => by
        obtain ⟨hkkM, eqkk⟩ := hkr_map k hk
        have hDM := har_sub _ hD
        have l1 : D ∈ KW k k ↔ ∃ y : V, op D y ∈ kRank k k :=
          ⟨fun h => ⟨app (kRank k k) D, (op_mem_rank (KRel_def k k)).mpr ⟨h, rfl⟩⟩,
            fun ⟨_, hop⟩ => ((op_mem_rank (KRel_def k k)).mp hop).1⟩
        have l2 : app q D ∈ KW (app q k) (app q k) ↔
            ∃ y : V, op (app q D) y ∈ kRank (app q k) (app q k) :=
          ⟨fun h => ⟨app (kRank (app q k) (app q k)) (app q D),
              (op_mem_rank (KRel_def (app q k) (app q k))).mpr ⟨h, rfl⟩⟩,
            fun ⟨_, hop⟩ => ((op_mem_rank (KRel_def (app q k) (app q k))).mp hop).1⟩
        have s1 := sat_inDomF hM (v := env2 (kRank k k) D) (k := true) (D := false) hkkM hDM
        have s2 := sat_inDomF hM (v := fun i => app q (env2 (kRank k k) D i))
          (k := true) (D := false) (ej.1.app hkkM) (ej.1.app hDM)
        simp only [env2, eqkk] at s1 s2
        exact l1.trans (s1.symm.trans ((ej.2 (inDomF true false) (env2 (kRank k k) D)
          (env2_in hkkM hDM)).trans (s2.trans l2.symm)))
      kr := fun k hk D hD => by
        obtain ⟨hkkM, eqkk⟩ := hkr_map k hk
        rw [elem_app hM ej heM hkkM (har_sub _ hD), eqkk]
      lists := fun k hk s hs => by
        obtain ⟨hppkM, eqpp⟩ := hpow2 k hk
        have h := elem_isFun hM ej (har_sub _ hs) hwM hppkM
        rw [fixw, eqpp] at h
        exact h }
  have ml : LowerMap θ (localRecord θ) q :=
    { toAction := act
      previous := fun k hk a ha => by
        have hkM := har_sub _ (arena_ord ot hk)
        have haM' := har_sub _ ha
        have hGkM := app_mem_of_trans hM heM hGM (x := k)
        rw [elem_app hM ej heM hGkM haM', elem_app hM ej heM hGM hkM, fixG] }
  obtain ⟨hkhM, eqkh⟩ := hkr_map h (self_mem_succ h)
  rw [fixh] at eqkh
  exact ⟨ml, hkhM, eqkh⟩

/-- Theorem A2 (Pure `Elementary M q` Version — ZERO `Control` tables!):
If `δ` satisfies `TwoMapsFork δ`, AND for every thin `h > δ`, thin `L > h`, and
`ω`-sequence of ordinals `r : ω → L`, there is a transitive set `M` containing the
four `h`-definable sets `{h, arena (succ h), localRecord (succ h), kRankTable h}` and
an `Elementary M q` fixing those four sets and fixing every ordinal `app r n` (`n ∈ ω`)
pointwise while moving some ordinal below `δ`, then `False`. -/
theorem no_fork_and_elementary_pointwise_omega_ord_fixing {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ)
    (ordSeqFix : ∀ h L r : V, Ord h → Thin h → δ ∈ h →
      Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
      ∃ M q : V, TransSet M ∧ Elementary M q ∧
        h ∈ M ∧ arena (succ h) ∈ M ∧ localRecord (succ h) ∈ M ∧ kRankTable h ∈ M ∧
        app q h = h ∧ app q (arena (succ h)) = arena (succ h) ∧
        app q (localRecord (succ h)) = localRecord (succ h) ∧
        app q (kRankTable h) = kRankTable h ∧
        (∀ n, n ∈ omega V → app q (app r n) = app r n) ∧
        (∃ x, x ∈ δ ∧ app q x ≠ x)) :
    False := by
  apply no_fork_and_fragment_pointwise_omega_ord_fixing od fork
  intro h L r oh th dh ol tl hl hf
  obtain ⟨M, q, hM, ej, hhM, haM, hGM, hKM, fixh, fixa, fixG, fixK, hfixr, hmoved⟩ :=
    ordSeqFix h L r oh th dh ol tl hl hf
  obtain ⟨ml, hkhM, eqkh⟩ :=
    elementary_gives_lowerMap_and_kRank oh hM ej hhM haM hGM hKM fixh fixa fixG fixK
  exact ⟨M, q, hM, ej.fragment hM, ml, fixh, hkhM, eqkh, hfixr, hmoved⟩

/-- Theorem A2' (Pure `Elementary M q` Version, fixing `r : ω → L` as a set). -/
theorem no_fork_and_elementary_omega_ord_fixing {δ : V} (od : Ord δ)
    (fork : TwoMapsFork δ)
    (ordSeqFix : ∀ h L r : V, Ord h → Thin h → δ ∈ h →
      Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
      ∃ M q : V, TransSet M ∧ Elementary M q ∧
        h ∈ M ∧ arena (succ h) ∈ M ∧ localRecord (succ h) ∈ M ∧ kRankTable h ∈ M ∧ r ∈ M ∧
        app q h = h ∧ app q (arena (succ h)) = arena (succ h) ∧
        app q (localRecord (succ h)) = localRecord (succ h) ∧
        app q (kRankTable h) = kRankTable h ∧ app q r = r ∧
        (∃ x, x ∈ δ ∧ app q x ≠ x)) :
    False := by
  apply no_fork_and_elementary_pointwise_omega_ord_fixing od fork
  intro h L r oh th dh ol tl hl hf
  obtain ⟨M, q, hM, ej, hhM, haM, hGM, hKM, hrM, fixh, fixa, fixG, fixK, fixr, hmoved⟩ :=
    ordSeqFix h L r oh th dh ol tl hl hf
  obtain ⟨ml, _, _⟩ :=
    elementary_gives_lowerMap_and_kRank oh hM ej hhM haM hGM hKM fixh fixa fixG fixK
  exact ⟨M, q, hM, ej, hhM, haM, hGM, hKM, fixh, fixa, fixG, fixK,
    fragment_seq_fixes_vals hM (ej.fragment hM) ml.num hf hrM fixr, hmoved⟩

end ElementaryAbsoluteness

end
end Boundary

/-! ## Section 6: Liftings to Every Model of First-Order ZF (`ModelsZFAxioms V`) -/

section ModelsZFAxiomsBoundary

variable {V : Type} [Membership V V]

theorem ModelsZFAxioms.no_uniform_param_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, Boundary.UniformParamFixing δ := by
  letI := m.modelsZF.interface
  exact Boundary.no_uniform_param_fixing

theorem ModelsZFAxioms.no_uniform_param_fixing_all (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, Boundary.UniformParamFixingAll δ := by
  letI := m.modelsZF.interface
  exact Boundary.no_uniform_param_fixing_all

theorem ModelsZFAxioms.no_bounded_totally_reinhardt (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, Boundary.BoundedTotallyReinhardt δ := by
  letI := m.modelsZF.interface
  exact Boundary.no_bounded_totally_reinhardt

theorem ModelsZFAxioms.unbounded_witnesses_for_param_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, Ord δ →
      ∃ M : V, TransSet M ∧ δ ∈ M ∧
        ∀ N j, TransSet N → M ∈ N → Elementary N j → app j M = M →
          (∀ x, x ∈ δ → app j x = x) ∧ (∀ c, CriticalAt j c → c ∉ δ ∧ δ ⊆ c) := by
  letI := m.modelsZF.interface
  exact fun _ od => Boundary.unbounded_witnesses_for_param_fixing od

theorem ModelsZFAxioms.no_fork_and_fragment_omega_ord_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, Ord δ → Boundary.TwoMapsFork δ →
      (∀ h L r : V, Ord h → Thin h → δ ∈ h →
        Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
        ∃ M q : V, TransSet M ∧ Fragment M q ∧
          Boundary.localRankParam h ∈ M ∧
          app q (Boundary.localRankParam h) = Boundary.localRankParam h ∧
          r ∈ M ∧ app q r = r ∧
          (∃ x, x ∈ δ ∧ app q x ≠ x)) →
      False := by
  letI := m.modelsZF.interface
  exact fun _ od fork h => Boundary.no_fork_and_fragment_omega_ord_fixing od fork h

theorem ModelsZFAxioms.no_fork_and_fragment_param_pointwise_omega_ord_fixing
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, Ord δ → Boundary.TwoMapsFork δ →
      (∀ h L r : V, Ord h → Thin h → δ ∈ h →
        Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
        ∃ M q : V, TransSet M ∧ Fragment M q ∧
          Boundary.localRankParam h ∈ M ∧
          app q (Boundary.localRankParam h) = Boundary.localRankParam h ∧
          (∀ n, n ∈ omega V → app q (app r n) = app r n) ∧
          (∃ x, x ∈ δ ∧ app q x ≠ x)) →
      False := by
  letI := m.modelsZF.interface
  exact fun _ od fork h => Boundary.no_fork_and_fragment_param_pointwise_omega_ord_fixing od fork h

theorem ModelsZFAxioms.no_fork_and_elementary_omega_ord_fixing (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ δ : V, Ord δ → Boundary.TwoMapsFork δ →
      (∀ h L r : V, Ord h → Thin h → δ ∈ h →
        Ord L → Thin L → h ∈ L → IsFun r (omega V) L →
        ∃ M q : V, TransSet M ∧ Elementary M q ∧
          h ∈ M ∧ arena (succ h) ∈ M ∧ localRecord (succ h) ∈ M ∧
          Boundary.kRankTable h ∈ M ∧ r ∈ M ∧
          app q h = h ∧ app q (arena (succ h)) = arena (succ h) ∧
          app q (localRecord (succ h)) = localRecord (succ h) ∧
          app q (Boundary.kRankTable h) = Boundary.kRankTable h ∧ app q r = r ∧
          (∃ x, x ∈ δ ∧ app q x ≠ x)) →
      False := by
  letI := m.modelsZF.interface
  exact fun _ od fork h => Boundary.no_fork_and_elementary_omega_ord_fixing od fork h

end ModelsZFAxiomsBoundary

end Bk

#print axioms Bk.Boundary.Elementary.restrict
#print axioms Bk.Boundary.exists_rigid_below
#print axioms Bk.Boundary.no_uniform_param_fixing
#print axioms Bk.Boundary.no_uniform_param_fixing_all
#print axioms Bk.Boundary.no_bounded_totally_reinhardt
#print axioms Bk.Boundary.unbounded_witnesses_for_param_fixing
#print axioms Bk.Boundary.fixed_ambient_omits_barrier
#print axioms Bk.Boundary.twoMaps_decomposition
#print axioms Bk.Boundary.fork_control_exists
#print axioms Bk.Boundary.fragment_kRank_fixes_ultra
#print axioms Bk.Boundary.no_fork_and_fragment_pointwise_omega_ord_fixing
#print axioms Bk.Boundary.no_fork_and_fragment_omega_ord_fixing
#print axioms Bk.Boundary.no_fork_and_fragment_param_pointwise_omega_ord_fixing
#print axioms Bk.Boundary.elementary_gives_lowerMap_and_kRank
#print axioms Bk.Boundary.no_fork_and_elementary_pointwise_omega_ord_fixing
#print axioms Bk.Boundary.no_fork_and_elementary_omega_ord_fixing
#print axioms Bk.ModelsZFAxioms.no_uniform_param_fixing
#print axioms Bk.ModelsZFAxioms.no_uniform_param_fixing_all
#print axioms Bk.ModelsZFAxioms.no_bounded_totally_reinhardt
#print axioms Bk.ModelsZFAxioms.unbounded_witnesses_for_param_fixing
#print axioms Bk.ModelsZFAxioms.no_fork_and_fragment_omega_ord_fixing
#print axioms Bk.ModelsZFAxioms.no_fork_and_fragment_param_pointwise_omega_ord_fixing
#print axioms Bk.ModelsZFAxioms.no_fork_and_elementary_omega_ord_fixing
