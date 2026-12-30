import Verify

/-!
# Team 8-A: Forensic Two-Call Decomposition, Infinite Twin-Series Orbits,
# ω-Closed Proto-Berkeley Refutation, and Finite Successor-Tower Cliff

Built directly on top of `Verify` (zero `sorry`, zero custom axioms).

## Main Results
1. **Section 1 — Forensic Minimal Two-Call Decomposition & Infinite Orbit Law**:
   - `Call1Holds δ` (single `OD({δ})` parameter request) alone produces the `TwoMaps`
     fork `(h, d, e)` (`Call1Holds.two_maps`).
   - `TwoCallProto δ := Call1Holds δ ∧ Call2Holds δ` isolates the exact two calls
     used in `No-Berkeley`, and `no_twoCall_proto : ¬ ∃ δ, TwoCallProto δ`.
   - `twinSeries_infinite_aperiodic_orbit`: for any `TwoMaps` pair `(h, d, e)` with
     `TwinSeries s`, any transitive `M ∋ s` and `q` with `Fragment M q` (in particular
     any `Elementary M q`) satisfying `LowerMap (succ h) (localRecord (succ h)) q`,
     `app q h = h`, and moving some `c ∈ δ` (`app q c ≠ c`), all finite iterates
     `iterApp q n s` (`n : Nat`) are pairwise distinct.
2. **Section 2 — Pure-`ZF` Refutation of `ω`-Closed Proto-Berkeley (`OmegaClosedProtoBerkeley`)**:
   - Defines `OmegaClosed M` (`∀ f, IsFun f (omega V) M → f ∈ M`), `CofGtOmega ρ`,
     and `OmegaClosedProtoBerkeley δ` (using FULL `Elementary M j`, NOT `Fragment`).
   - Constructs the explicit `ω`-closed pinning hull `omegaPinHull δ p ρ` in pure `ZF`
     and proves `no_omegaClosed_proto_berkeley : (∃ ρ, CofGtOmega ρ) → ¬ ∃ δ, OmegaClosedProtoBerkeley δ`.
   - Proves `no_iterSucc_proto_berkeley`: for any fixed finite `n : Nat`, restricting to
     `n`-fold transitive successor extensions `iterSucc n N` still refutes Proto-Berkeley.
3. **Section 3 — Explicit Non-Vacuity & Non-Degeneracy Audit**:
   - Proves `omegaPinHull` is genuinely transitive, contains `δ`, is `ω`-closed, and
     admits `Elementary M (graph M id)`.
   - Proves `Elementary.crit_gt_omega`, `Elementary.crit_is_limit`, and
     `Elementary.crit_is_cardinal` (ruling out non-cardinals such as `ω + ω` in `V = L`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 0: General Helpers -/

theorem up_eq_iff_parts {a b c d : V} (h : up a b = up c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := mem_up.mp (h ▸ mem_up.mpr (.inl rfl))
  have hb : b = c ∨ b = d := mem_up.mp (h ▸ mem_up.mpr (.inr rfl))
  have hc : c = a ∨ c = b := mem_up.mp (h.symm ▸ mem_up.mpr (.inl rfl))
  have hd : d = a ∨ d = b := mem_up.mp (h.symm ▸ mem_up.mpr (.inr rfl))
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · rcases hb with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> exact .inl ⟨rfl, rfl⟩

theorem up_singleton_inj {a b : V} (h : up a a = up b b) : a = b := by
  rcases up_eq_iff_parts h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

theorem Elementary.id_self (M : V) : Elementary M (graph M (fun x => x)) := by
  have did : T₁ (fun x : V => x) := by definable
  refine ⟨isFun_graph did (fun _ hx => hx), ?_⟩
  intro ι φ v hv
  have heq : (fun i => app (graph M (fun x => x)) (v i)) = v := by
    funext i
    exact app_graph did (hv i)
  rw [heq]

/-! ## Section 1: Forensic Minimal Two-Call Decomposition & Infinite Orbit Law -/

/-- Exact `OD({δ})` prediction function from `WeakProto.fork` (`Escape.lean:154`). -/
def forkPred (δ h z : V) : V :=
  desc (fun k => ∃ i : V, Landing h i ∧ graph δ (app i) = z ∧ app i h = k)

theorem forkPred_df {Γ : Ctx V} {d h z : Γ.I → V}
    (dd : DT Γ d) (dh : DT Γ h) (dz : DT Γ z) :
    DT Γ (fun i => forkPred (d i) (h i) (z i)) := by
  unfold forkPred
  definable

/-- Exact `OD({δ})` diagonal height sequence `H : δ → Ord` (`Escape.lean:100`). -/
def forkSeq (δ : V) : V :=
  recGraph δ (fun x y => x ∈ y) (nextTest δ (forkPred δ))

/-- Exact `OD({δ})` upper bound ordinal `θ` (`Escape.lean:124`). -/
def forkTheta (δ : V) : V :=
  aboveSet (repl δ (app (forkSeq δ)))

/-- Exact Call #1 control predicate at `δ` (depends ONLY on `δ`). -/
def Call1Req (δ j : V) : Prop :=
  (Action δ j ∧ ∀ x, x ∈ δ → app j (app (forkSeq δ) x) = app (forkSeq δ) (app j x)) ∧
  (∀ h, h ∈ forkTheta δ → Thin h → Landing h j)

/-- `Call1Req δ` is a `Control` condition definable from `δ` alone. -/
theorem control_call1 (δ : V) : Control (Call1Req δ) := by
  have dH : T₁ (app (forkSeq δ)) := by definable
  have ot : Ord (forkTheta δ) := ord_aboveSet _
  exact ((control_action δ).and (control_op1 δ (app (forkSeq δ)) dH)).and
    (control_landing (forkTheta δ) ot)

/-- Call #1 alone: a single `OD({δ})` control request. -/
def Call1Holds (δ : V) : Prop :=
  Ord δ ∧ ∃ j c, CriticalAt j c ∧ c ∈ δ ∧ Call1Req δ j

/-- Call #2 alone: fixing `(h, s)` and `LowerMap (succ h) (localRecord (succ h))` for thin
`h > δ` and `s : ω → KW h h`. -/
def Call2Holds (δ : V) : Prop :=
  ∀ h s, Ord h → Thin h → δ ⊆ h → ListAt h s →
    (∀ n, n ∈ omega V → app s n ∈ KW h h) →
    ∃ q c, CriticalAt q c ∧ c ∈ δ ∧
      LowerMap (succ h) (localRecord (succ h)) q ∧ app q h = h ∧ app q s = s

/-- Exact minimal 2-call hypothesis extracted from `No-Berkeley`. -/
def TwoCallProto (δ : V) : Prop := Call1Holds δ ∧ Call2Holds δ

/-- `WeakProto δ` implies `TwoCallProto δ`. -/
theorem WeakProto.toTwoCall {δ : V} (pr : WeakProto δ) : TwoCallProto δ := by
  refine ⟨⟨pr.1, ?_⟩, ?_⟩
  · obtain ⟨j, c, cp, hc, _, hreq⟩ := pr.2.obtain_control (control_call1 δ)
    exact ⟨j, c, cp, hc, hreq⟩
  · intro h s _ _ _ _ _
    have ctrl := ((control_lower (succ h) (localRecord (succ h))).and
      (control_fixed h)).and (control_fixed s)
    obtain ⟨q, c, cp, hc, _, ⟨m, eqh⟩, eqs⟩ := pr.2.obtain_control ctrl
    exact ⟨q, c, cp, hc, m, eqh, eqs⟩

/-- Call #1 alone produces the `TwoMaps` fork `(h, d, e)`. -/
theorem Call1Holds.two_maps {δ : V} (h1 : Call1Holds δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := h1.1
  have df : T₂ (forkPred δ) := by intro Γ x y dx dy; exact forkPred_df (DT.par δ) dx dy
  have many : ∀ a : V, Ord a → ∃ h : V, Ord h ∧ Thin h ∧ a ∈ h :=
    fun _ ha => exists_thin_above ha
  have spec : ∀ i, i ∈ δ → Ord (app (forkSeq δ) i) ∧ Thin (app (forkSeq δ) i) ∧
      δ ∈ app (forkSeq δ) i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (forkPred δ (app (forkSeq δ) x) z) →
        forkPred δ (app (forkSeq δ) x) z ∈ app (forkSeq δ) i := by
    intro i hi
    have ev : app (forkSeq δ) i = nextTest δ (forkPred δ) i (forkSeq δ) :=
      (mem_wfOn δ).rec_eq (by definable) (nextTest_def _ df) (nextTest_local od df) hi
    rw [ev]
    let B := fun x => repl (funcs δ δ) (fun z => forkPred δ (app (forkSeq δ) x) z)
    have db : T₁ B := by unfold B; definable
    obtain ⟨o, t, cover⟩ := past_spec many (bin (up δ δ) (un (repl i B)))
    refine ⟨o, t, cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))), ?_⟩
    intro x hx z hz ofv
    have dz : T₁ (forkPred δ (app (forkSeq δ) x)) := by definable
    exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
      ⟨B x, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩)))
  have dH : T₁ (app (forkSeq δ)) := by definable
  have bnd : ∀ i, i ∈ δ → app (forkSeq δ) i ∈ forkTheta δ := fun i hi =>
    mem_aboveSet (spec _ hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  obtain ⟨j, c, cp, hc, ⟨act, eval⟩, use⟩ := h1.2
  have cc := (act.increasing od hc).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := spec c hc
  let h := app (forkSeq δ) c
  have pj : Landing h j := use h (bnd c hc) th
  have bad : app j h ≠ forkPred δ h (graph δ (app j)) := by
    intro eq
    have ev := (eval c hc).symm.trans eq
    have z : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) act.ord)
    have all := spec (app j c) (act.ord c hc)
    have ofv : Ord (forkPred δ h (graph δ (app j))) := ev ▸ all.1
    have lt := all.2.2.2 c cc _ z ofv
    rw [← ev] at lt
    exact mem_not_self _ lt
  have wit : ∃ i : V, Landing h i ∧ graph δ (app i) = graph δ (app j) ∧
      app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold forkPred
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨h, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (ne same).elim
  · exact ⟨h, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

/-- Direct witness extraction from a single Call #2 embedding `q` (no `WeakProto` needed). -/
theorem localWitness_of_lower {δ h s q x : V} (od : Ord δ) (oh : Ord h) (dh : δ ⊆ h)
    (wf : WFOn (KW h h) (KRel h h)) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h)
    (m : LowerMap (succ h) (localRecord (succ h)) q)
    (eqh : app q h = h) (eqs : app q s = s)
    (hx : x ∈ δ) (hmove : app q x ≠ x) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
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
    exact hmove
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hxh, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hx le, w⟩

/-- Core contradiction: NO `LowerMap` moving a point below `δ` can fix both `h` and a
`TwinSeries` `s`. -/
theorem twinSeries_no_fixing_lower {δ h d e b s q x : V}
    (od : Ord δ) (oh : Ord h) (th : Thin h) (dh : δ ∈ h)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (agree : ∀ z, z ∈ δ → app d z = app e z)
    (w : TwinSeries h d e b s)
    (m : LowerMap (succ h) (localRecord (succ h)) q)
    (eqh : app q h = h) (eqs : app q s = s)
    (hx : x ∈ δ) (hmove : app q x ≠ x) : False := by
  obtain ⟨xd, t, ht, g, pass, moved⟩ :=
    localWitness_of_lower od oh (oh.mem_subset dh) (th.kwf oh) w.list w.each
      m eqh eqs hx hmove
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

/-- Unconditional refutation of `TwoCallProto` in pure `ZF`. -/
theorem no_twoCall_proto : ¬ ∃ δ : V, TwoCallProto δ := by
  rintro ⟨δ, h1, h2⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := h1.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨q, c, cp, hc, m, eqh, eqs⟩ := h2 h s oh th (oh.mem_subset dh) w.list w.each
  exact twinSeries_no_fixing_lower h1.1 oh th dh md me kl agree w m eqh eqs hc cp.2.1

/-- Finite metatheory iteration of `app q` on a set `x`. -/
def iterApp (q : V) : Nat → V → V
  | 0, x => x
  | n + 1, x => app q (iterApp q n x)

theorem iterApp_df (q : V) (k : Nat) : T₁ (iterApp q k) := by
  induction k with
  | zero => intro Γ x dx; exact dx
  | succ n ih => intro Γ x dx; exact app_df (DT.par q) (ih dx)

theorem iterApp_add (q : V) (m n : Nat) (x : V) :
    iterApp q (m + n) x = iterApp q m (iterApp q n x) := by
  induction m with
  | zero => simp [iterApp]
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (app q) ih

/-- Graph of the `k`-th iterate of `q` on a domain `M`. -/
def iterGraph (M q : V) (k : Nat) : V :=
  graph M (iterApp q k)

theorem iterApp_mem_of_selfMap {M q : V} (hf : IsFun q M M) (k : Nat) :
    ∀ x, x ∈ M → iterApp q k x ∈ M := by
  induction k with
  | zero => intro x hx; exact hx
  | succ n ih => intro x hx; exact hf.app (ih x hx)

theorem Fragment.iterGraph_fragment {M q : V} (hM : TransSet M) (fq : Fragment M q) (k : Nat) :
    Fragment M (iterGraph M q k) := by
  have df : T₁ (iterApp q k) := iterApp_df q k
  have hcl : ∀ x, x ∈ M → iterApp q k x ∈ M := iterApp_mem_of_selfMap fq.selfMap k
  have ev : ∀ x, x ∈ M → app (iterGraph M q k) x = iterApp q k x :=
    fun _ hx => app_graph df hx
  refine ⟨isFun_graph df hcl, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [ev x hx, ev y hy]
    clear df hcl ev
    induction k with
    | zero => exact Iff.rfl
    | succ n ih =>
      exact ih.trans (fq.preserves (iterApp_mem_of_selfMap fq.selfMap n x hx)
        (iterApp_mem_of_selfMap fq.selfMap n y hy))
  · intro x y hx hy
    rw [ev x hx, ev y hy]
    clear df hcl ev
    induction k with
    | zero => exact Iff.rfl
    | succ n ih =>
      exact ih.trans (fq.injective (iterApp_mem_of_selfMap fq.selfMap n x hx)
        (iterApp_mem_of_selfMap fq.selfMap n y hy))
  · intro x hx ht
    rw [ev x hx]
    clear df hcl ev
    induction k with
    | zero => exact ht
    | succ n ih => exact fq.top (iterApp_mem_of_selfMap fq.selfMap n x hx) ih
  · intro x y hxy
    obtain ⟨hx, hy⟩ := up_parts hM hxy
    rw [ev _ hxy, ev x hx, ev y hy]
    clear df hcl ev
    induction k with
    | zero => rfl
    | succ n ih =>
      change app q (iterApp q n (up x y)) = up (app q (iterApp q n x)) (app q (iterApp q n y))
      have hun : iterApp q n (up x y) ∈ M := iterApp_mem_of_selfMap fq.selfMap n _ hxy
      rw [ih] at hun ⊢
      exact fq.unordered hun

theorem iterApp_fixed_of_fixed {q a : V} (hf : app q a = a) (k : Nat) :
    iterApp q k a = a := by
  induction k with
  | zero => rfl
  | succ n ih => change app q (iterApp q n a) = a; rw [ih, hf]

theorem Fragment.iterApp_inj {M q : V} (fq : Fragment M q) (k : Nat) :
    ∀ x y, x ∈ M → y ∈ M → iterApp q k x = iterApp q k y → x = y := by
  induction k with
  | zero => intro x y _ _ h; exact h
  | succ n ih =>
    intro x y hx hy h
    exact ih x y hx hy ((fq.injective (iterApp_mem_of_selfMap fq.selfMap n x hx)
      (iterApp_mem_of_selfMap fq.selfMap n y hy)).mpr h)

theorem Action.iterApp_strict_move {θ q c : V} (ot : Ord θ) (act : Action θ q)
    (hc : c ∈ θ) (hmove : app q c ≠ c) (k : Nat) :
    c ∈ iterApp q (k + 1) c := by
  induction k with
  | zero =>
    exact (act.increasing ot hc).resolve_left (Ne.symm hmove)
  | succ n ih =>
    have h1 : iterApp q (n + 1) c ∈ θ := by
      clear ih
      induction (n + 1) with
      | zero => exact hc
      | succ m ihm => exact act.ord _ ihm
    have hstep : app q c ∈ app q (iterApp q (n + 1) c) :=
      (act.mem c (arena_ord ot hc) _ (arena_ord ot h1)).mp ih
    have h0 : c ∈ app q c := (act.increasing ot hc).resolve_left (Ne.symm hmove)
    exact (ot.mem (act.ord _ h1)).mem_trans hstep h0

/-- **Theorem 4 (Infinite Aperiodic Orbit of Every TwinSeries)**:
Given any `TwoMaps` pair `(d, e)` at thin `h > δ` with `TwinSeries s`, let `p_low` be the
`OD({h})` control parameter for `LowerMap (succ h) (localRecord (succ h))`. Then for EVERY
transitive `M` containing `p_low, h, s` and EVERY `Fragment M q` (in particular every
`Elementary M q`) fixing `p_low` and `h` and moving some ordinal `c ∈ δ`, the forward orbit
`{iterApp q n s : n ∈ ℕ}` consists of infinitely many pairwise distinct elements! -/
theorem twinSeries_infinite_aperiodic_orbit {δ h d e b s : V}
    (od : Ord δ) (oh : Ord h) (th : Thin h) (dh : δ ∈ h)
    (md : Landing h d) (me : Landing h e) (kl : app d h ∈ app e h)
    (agree : ∀ z, z ∈ δ → app d z = app e z)
    (w : TwinSeries h d e b s) :
    ∃ p_low : V,
      (∀ {M q : V}, TransSet M → Fragment M q → p_low ∈ M → app q p_low = p_low →
        LowerMap (succ h) (localRecord (succ h)) q) ∧
      ∀ {M q c : V}, TransSet M → Fragment M q →
        p_low ∈ M → app q p_low = p_low →
        h ∈ M → app q h = h → s ∈ M →
        c ∈ δ → app q c ≠ c →
        ∀ m n : Nat, m ≠ n → iterApp q m s ≠ iterApp q n s := by
  obtain ⟨p_low, hp_low⟩ := control_lower (succ h) (localRecord (succ h))
  refine ⟨p_low, fun hM fq hm he => hp_low hM fq hm he, ?_⟩
  intro M q c hM fq hpM hpfix hhM hhfix hsM hc hmove m n hne heq
  -- Without loss of generality assume `m < n`, cancel `m` applications, set `k = n - m ≥ 1`.
  suffices hlt : ∀ a k : Nat, iterApp q a s = iterApp q (a + (k + 1)) s → False by
    rcases Nat.lt_or_gt_of_ne hne with hmn | hnm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
      have hk' : n = m + (k + 1) := by omega
      exact hlt m k (hk' ▸ heq)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hnm
      have hk' : m = n + (k + 1) := by omega
      exact hlt n k (hk' ▸ heq.symm)
  intro a k hloop
  rw [iterApp_add] at hloop
  have hfix_k : iterApp q (k + 1) s = s := by
    have hin : iterApp q (k + 1) s ∈ M := iterApp_mem_of_selfMap fq.selfMap (k + 1) s hsM
    exact (fq.iterApp_inj a _ s hin hsM hloop.symm)
  let qk := iterGraph M q (k + 1)
  have fqk : Fragment M qk := fq.iterGraph_fragment hM (k + 1)
  have evM : ∀ x, x ∈ M → app qk x = iterApp q (k + 1) x :=
    fun _ hx => app_graph (iterApp_df q (k + 1)) hx
  have hpk : app qk p_low = p_low := (evM p_low hpM).trans (iterApp_fixed_of_fixed hpfix (k + 1))
  have hhk : app qk h = h := (evM h hhM).trans (iterApp_fixed_of_fixed hhfix (k + 1))
  have hsk : app qk s = s := (evM s hsM).trans hfix_k
  have mk : LowerMap (succ h) (localRecord (succ h)) qk := hp_low hM fqk hpM hpk
  have mq : LowerMap (succ h) (localRecord (succ h)) q := hp_low hM fq hpM hpfix
  have hc_sh : c ∈ succ h := mem_succ.mpr (.inl (oh.mem_trans dh hc))
  have hcM : c ∈ M := hM h hhM c (oh.mem_trans dh hc)
  have hmove_k : app qk c ≠ c := by
    rw [evM c hcM]
    intro hcfix
    have hstrict := mq.1.iterApp_strict_move oh.succ hc_sh hmove k
    rw [hcfix] at hstrict
    exact mem_not_self c hstrict
  exact twinSeries_no_fixing_lower od oh th dh md me kl agree w mk hhk hsk hc hmove_k

/-! ## Section 2: Pure-`ZF` Refutation of `ω`-Closed Proto-Berkeley -/

/-- A set `M` is `ω`-closed if every function `ω → M` belongs to `M`. -/
def OmegaClosed (M : V) : Prop :=
  ∀ f, IsFun f (omega V) M → f ∈ M

/-- An ordinal `ρ` has cofinality strictly greater than `ω`. -/
def CofGtOmega (ρ : V) : Prop :=
  Ord ρ ∧ omega V ∈ ρ ∧
  ∀ g, IsFun g (omega V) ρ → ∃ b, b ∈ ρ ∧ ∀ n, n ∈ omega V → app g n ∈ b

/-- Every `RegularUncountable` cardinal satisfies `CofGtOmega`. -/
theorem RegularUncountable.cofGtOmega {ρ : V} (hr : RegularUncountable ρ) : CofGtOmega ρ :=
  ⟨hr.1.1, hr.2.1, fun g hg => hr.2.2.2 (omega V) hr.2.1 g hg⟩

theorem CofGtOmega.succ_mem {ρ b : V} (hρ : CofGtOmega ρ) (hb : b ∈ ρ) : succ b ∈ ρ := by
  let g := graph (omega V) (fun _ => b)
  have dg : T₁ (fun _ : V => b) := by definable
  have hg : IsFun g (omega V) ρ := isFun_graph dg (fun _ _ => hb)
  obtain ⟨c, hc, hlt⟩ := hρ.2.2 g hg
  have hbc : b ∈ c := by
    have h0 := hlt ∅ empty_mem_omega
    rw [app_graph dg empty_mem_omega] at h0
    exact h0
  have hsub : succ b ⊆ c := by
    intro z hz
    rcases mem_succ.mp hz with h | rfl
    · exact (hρ.1.mem hc).mem_trans hbc h
    · exact hbc
  exact hρ.1.subset_mem (hρ.1.mem hb).succ hc hsub

/-- `ω`-Closed Proto-Berkeley using FULL `Elementary M j` (strictly non-degenerate!). -/
def OmegaClosedProtoBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ M, TransSet M → δ ∈ M → OmegaClosed M →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ c ∈ δ

/-- Non-ordinal canonical code `p' = {{p, {p}}}` for pinning any set `p`. -/
def pinCode (p : V) : V :=
  up (up p (up p p)) (up p (up p p))

theorem pinCode_not_ord (p : V) : ¬ Ord (pinCode p) := by
  intro ho
  have h1 : up p (up p p) ∈ pinCode p := mem_up.mpr (.inl rfl)
  have h2 : p ∈ up p (up p p) := mem_up.mpr (.inl rfl)
  have h3 : p ∈ pinCode p := ho.1 _ h1 p h2
  have heq : p = up p (up p p) := (mem_up.mp h3).elim id id
  rw [← heq] at h2
  exact mem_not_self p h2

theorem pinCode_inj {p q : V} (h : pinCode p = pinCode q) : p = q := by
  have h1 : up p (up p p) = up q (up q q) := up_singleton_inj h
  rcases up_eq_iff_parts h1 with ⟨hp, _⟩ | ⟨hp, hq⟩
  · exact hp
  · have hmem : q ∈ p := hp ▸ mem_up.mpr (.inl rfl)
    have hmem' : p ∈ q := hq.symm ▸ mem_up.mpr (.inl rfl)
    exact (mem_asymm hmem hmem').elim

def pinBase (δ p : V) : V :=
  hull (op δ (op (omega V) (pinCode p)))

def pinTag (δ p : V) : V :=
  up (pinBase δ p) (pinCode p)

theorem pinBase_trans (δ p : V) : TransSet (pinBase δ p) := trans_hull _

theorem pinBase_parts (δ p : V) :
    δ ∈ pinBase δ p ∧ omega V ∈ pinBase δ p ∧ pinCode p ∈ pinBase δ p ∧ p ∈ pinBase δ p := by
  have hA := pinBase_trans δ p
  have hroot : op δ (op (omega V) (pinCode p)) ∈ pinBase δ p := mem_own_hull _
  obtain ⟨hd, hrest⟩ := op_parts hA hroot
  obtain ⟨hω, hpc⟩ := op_parts hA hrest
  have hpair : up p (up p p) ∈ pinBase δ p := hA _ hpc _ (mem_up.mpr (.inl rfl))
  have hp : p ∈ pinBase δ p := hA _ hpair _ (mem_up.mpr (.inl rfl))
  exact ⟨hd, hω, hpc, hp⟩

/-- One closure step adding `ω`-sequences and their Kuratowski sub-parts. -/
def opImg (X n : V) : V := repl X (fun y => op n y)
def upImg (X n : V) : V := repl X (fun y => up n y)

theorem opImg_df {Γ : Ctx V} {X N : Γ.I → V} (dX : DT Γ X) (dN : DT Γ N) :
    DT Γ (fun i => opImg (X i) (N i)) := by
  unfold opImg
  definable

theorem upImg_df {Γ : Ctx V} {X N : Γ.I → V} (dX : DT Γ X) (dN : DT Γ N) :
    DT Γ (fun i => upImg (X i) (N i)) := by
  unfold upImg
  definable

def omegaClosureStep (X : V) : V :=
  bin (bin X (funcs (omega V) X))
    (bin (un (repl (omega V) (opImg X))) (un (repl (omega V) (upImg X))))

theorem omegaClosureStep_df {Γ : Ctx V} {X : Γ.I → V} (dX : DT Γ X) :
    DT Γ (fun i => omegaClosureStep (X i)) := by
  unfold omegaClosureStep
  definable

theorem mem_omegaClosureStep {X z : V} :
    z ∈ omegaClosureStep X ↔
      z ∈ X ∨ IsFun z (omega V) X ∨
      (∃ n, n ∈ omega V ∧ ∃ y, y ∈ X ∧ z = op n y) ∨
      (∃ n, n ∈ omega V ∧ ∃ y, y ∈ X ∧ z = up n y) := by
  unfold omegaClosureStep
  have dop1 : T₁ (opImg X) := by intro Γ n dn; exact opImg_df (DT.par X) dn
  have dup1 : T₁ (upImg X) := by intro Γ n dn; exact upImg_df (DT.par X) dn
  simp only [mem_bin, mem_funcs, mem_un]
  constructor
  · rintro ((hz | hz) | (⟨w, hw, hzw⟩ | ⟨w, hw, hzw⟩))
    · exact .inl hz
    · exact .inr (.inl hz)
    · obtain ⟨n, hn, rfl⟩ := (mem_repl dop1).mp hw
      obtain ⟨y, hy, rfl⟩ := (mem_repl (show T₁ (fun y => op n y) by definable)).mp hzw
      exact .inr (.inr (.inl ⟨n, hn, y, hy, rfl⟩))
    · obtain ⟨n, hn, rfl⟩ := (mem_repl dup1).mp hw
      obtain ⟨y, hy, rfl⟩ := (mem_repl (show T₁ (fun y => up n y) by definable)).mp hzw
      exact .inr (.inr (.inr ⟨n, hn, y, hy, rfl⟩))
  · rintro (hz | hz | ⟨n, hn, y, hy, rfl⟩ | ⟨n, hn, y, hy, rfl⟩)
    · exact .inl (.inl hz)
    · exact .inl (.inr hz)
    · refine .inr (.inl ⟨opImg X n, (mem_repl dop1).mpr ⟨n, hn, rfl⟩, ?_⟩)
      exact (mem_repl (show T₁ (fun y => op n y) by definable)).mpr ⟨y, hy, rfl⟩
    · refine .inr (.inr ⟨upImg X n, (mem_repl dup1).mpr ⟨n, hn, rfl⟩, ?_⟩)
      exact (mem_repl (show T₁ (fun y => up n y) by definable)).mpr ⟨y, hy, rfl⟩

theorem trans_omegaClosureStep {X : V} (hX : TransSet X) (hω : omega V ⊆ X) :
    TransSet (omegaClosureStep X) := by
  intro z hz w hw
  rcases mem_omegaClosureStep.mp hz with hzX | hfun | ⟨n, hn, y, hy, rfl⟩ | ⟨n, hn, y, hy, rfl⟩
  · exact mem_omegaClosureStep.mpr (.inl (hX z hzX w hw))
  · obtain ⟨n, hn, rfl⟩ := hfun.mem.mp hw
    exact mem_omegaClosureStep.mpr (.inr (.inr (.inl ⟨n, hn, app z n, hfun.app hn, rfl⟩)))
  · rcases mem_up.mp hw with rfl | rfl
    · exact mem_omegaClosureStep.mpr (.inr (.inr (.inr ⟨n, hn, n, hω n hn, rfl⟩)))
    · exact mem_omegaClosureStep.mpr (.inr (.inr (.inr ⟨n, hn, y, hy, rfl⟩)))
  · rcases mem_up.mp hw with hwn | hwy
    · exact mem_omegaClosureStep.mpr (.inl (hwn ▸ hω n hn))
    · exact mem_omegaClosureStep.mpr (.inl (hwy ▸ hy))

/-- Key non-transitivity lemmas for all elements adjoined by `omegaClosureStep`. -/
theorem not_trans_isFun_omega {f X : V} (hf : IsFun f (omega V) X) : ¬ TransSet f := by
  intro ht
  have h0 : op (∅ : V) (app f ∅) ∈ f := hf.op_mem.mpr ⟨empty_mem_omega, rfl⟩
  have h1 : up (∅ : V) ∅ ∈ op (∅ : V) (app f ∅) := mem_up.mpr (.inl rfl)
  have h2 : up (∅ : V) ∅ ∈ f := ht _ h0 _ h1
  obtain ⟨n, _, heq⟩ := hf.mem.mp h2
  have hnn : up n n ∈ up (∅ : V) ∅ := heq ▸ mem_up.mpr (.inl rfl)
  have hnn0 : up n n = ∅ := (mem_up.mp hnn).elim id id
  exact not_mem_empty n (hnn0 ▸ mem_up.mpr (.inl rfl))

theorem not_trans_op {n y : V} : ¬ TransSet (op n y) := by
  intro ht
  have h1 : up n n ∈ op n y := mem_up.mpr (.inl rfl)
  have h2 : n ∈ up n n := mem_up.mpr (.inl rfl)
  have h3 : n ∈ op n y := ht _ h1 _ h2
  rcases mem_up.mp h3 with heq | heq
  · rw [← heq] at h2; exact mem_not_self n h2
  · have h2' : n ∈ up n y := mem_up.mpr (.inl rfl)
    rw [← heq] at h2'; exact mem_not_self n h2'

theorem trans_up_mem_omega {n y : V} (ht : TransSet (up n y)) : up n y ∈ omega V := by
  have hn_sub : ∀ z, z ∈ n → z = y := by
    intro z hz
    have hzu : z ∈ up n y := ht n (mem_up.mpr (.inl rfl)) z hz
    rcases mem_up.mp hzu with rfl | rfl
    · exact (mem_not_self z hz).elim
    · rfl
  have hy_sub : ∀ z, z ∈ y → z = n := by
    intro z hz
    have hzu : z ∈ up n y := ht y (mem_up.mpr (.inr rfl)) z hz
    rcases mem_up.mp hzu with rfl | rfl
    · rfl
    · exact (mem_not_self z hz).elim
  have h1ω : up (∅ : V) ∅ ∈ omega V := by
    have heq : succ (∅ : V) = up ∅ ∅ := by
      apply ext; intro z; rw [mem_succ, mem_up]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) Or.inl,
             fun h => .inr (h.elim id id)⟩
    exact heq ▸ succ_mem_omega empty_mem_omega
  have h2ω : up (∅ : V) (up (∅ : V) ∅) ∈ omega V := by
    have h1eq : succ (∅ : V) = up ∅ ∅ := by
      apply ext; intro z; rw [mem_succ, mem_up]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) Or.inl,
             fun h => .inr (h.elim id id)⟩
    have h2eq : succ (succ (∅ : V)) = up ∅ (up ∅ ∅) := by
      apply ext; intro z; rw [mem_succ, mem_succ, mem_up, h1eq]
      exact ⟨fun h => h.elim (fun h' => h'.elim (fun h0 => (not_mem_empty z h0).elim) Or.inl) Or.inr,
             fun h => h.elim (fun h0 => .inl (.inr h0)) .inr⟩
    exact h2eq ▸ succ_mem_omega (succ_mem_omega empty_mem_omega)
  by_cases hn0 : n = ∅
  · subst n
    by_cases hy0 : y = ∅
    · subst y; exact h1ω
    · obtain ⟨w, hw⟩ := exists_mem hy0
      have hw0 : w = ∅ := hy_sub w hw
      have hy1 : y = up ∅ ∅ := by
        apply ext; intro z; rw [mem_up]
        exact ⟨fun hz => .inl (hy_sub z hz), fun h => h.elim (fun e => e ▸ hw0 ▸ hw) (fun e => e ▸ hw0 ▸ hw)⟩
      rw [hy1]; exact h2ω
  · obtain ⟨w, hw⟩ := exists_mem hn0
    have hwy : w = y := hn_sub w hw
    have hyn : y ∈ n := hwy ▸ hw
    have hy0 : y = ∅ := by
      apply ext; intro z
      refine ⟨fun hz => ?_, fun h0 => (not_mem_empty z h0).elim⟩
      have hzn : z = n := hy_sub z hz
      exact (mem_asymm hyn (hzn ▸ hz)).elim
    have hn1 : n = up ∅ ∅ := by
      apply ext; intro z; rw [mem_up]
      exact ⟨fun hz => .inl (hy0 ▸ hn_sub z hz),
             fun h => h.elim (fun e => e ▸ hy0 ▸ hyn) (fun e => e ▸ hy0 ▸ hyn)⟩
    have hcomm : up (up (∅ : V) ∅) ∅ = up ∅ (up ∅ ∅) := by
      apply ext; intro z; rw [mem_up, mem_up]; exact Or.comm
    rw [hn1, hy0, hcomm]; exact h2ω

/-- Transfinite `ω`-closure chain of length `ρ` starting from `A ∪ {A, {A, p'}}`. -/
def omegaChainStep (δ p α G : V) : V :=
  ifSet (α = ∅)
    (bin (pinBase δ p) (up (pinBase δ p) (pinTag δ p)))
    (omegaClosureStep (un (repl α (app G))))

theorem omegaChainStep_df (δ p : V) : T₂ (omegaChainStep δ p) := by
  unfold omegaChainStep
  definable

theorem omegaChainStep_local (δ p ρ : V) (oρ : Ord ρ) :
    PredLocal ρ (fun x y => x ∈ y) (omegaChainStep δ p) := by
  intro α hα u v heq
  unfold omegaChainStep
  by_cases h0 : α = ∅
  · rw [ifSet_pos h0, ifSet_pos h0]
  · rw [ifSet_neg h0, ifSet_neg h0]
    have hrepl : repl α (app u) = repl α (app v) := by
      apply ext; intro z
      rw [mem_repl (show T₁ (app u) by definable), mem_repl (show T₁ (app v) by definable)]
      have he : ∀ β, β ∈ α → app u β = app v β :=
        fun β hβ => app_eq_on (heq β (oρ.mem_trans hα hβ) hβ)
      exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (he β hβ)⟩,
             fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (he β hβ).symm⟩⟩
    rw [hrepl]

def omegaChain (δ p ρ : V) : V :=
  recGraph ρ (fun x y => x ∈ y) (omegaChainStep δ p)

def omegaPinHull (δ p ρ : V) : V :=
  un (repl ρ (app (omegaChain δ p ρ)))

theorem omegaChain_eq {δ p ρ α : V} (oρ : Ord ρ) (hα : α ∈ ρ) :
    app (omegaChain δ p ρ) α = omegaChainStep δ p α (omegaChain δ p ρ) :=
  (mem_wfOn ρ).rec_eq (by definable) (omegaChainStep_df δ p) (omegaChainStep_local δ p ρ oρ) hα

theorem omegaChain_zero {δ p ρ : V} (hρ : CofGtOmega ρ) :
    app (omegaChain δ p ρ) ∅ = bin (pinBase δ p) (up (pinBase δ p) (pinTag δ p)) := by
  have h0ρ : (∅ : V) ∈ ρ := hρ.1.mem_trans hρ.2.1 empty_mem_omega
  rw [omegaChain_eq hρ.1 h0ρ, omegaChainStep, ifSet_pos rfl]

theorem omegaChain_pos {δ p ρ α : V} (oρ : Ord ρ) (hα : α ∈ ρ) (hne : α ≠ ∅) :
    app (omegaChain δ p ρ) α =
      omegaClosureStep (un (repl α (app (omegaChain δ p ρ)))) := by
  rw [omegaChain_eq oρ hα, omegaChainStep, ifSet_neg hne]

theorem omegaChain_sub_hull {δ p ρ α : V} (hα : α ∈ ρ) :
    app (omegaChain δ p ρ) α ⊆ omegaPinHull δ p ρ := by
  intro x hx
  exact mem_un.mpr ⟨_, (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mpr ⟨α, hα, rfl⟩, hx⟩

theorem omegaChain_mono {δ p ρ α β : V} (oρ : Ord ρ) (hα : α ∈ ρ) (hβα : β ∈ α) :
    app (omegaChain δ p ρ) β ⊆ app (omegaChain δ p ρ) α := by
  rw [omegaChain_pos oρ hα (neEmpty_of_mem hβα)]
  intro x hx
  refine mem_omegaClosureStep.mpr (.inl (mem_un.mpr ?_))
  exact ⟨_, (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mpr ⟨β, hβα, rfl⟩, hx⟩

theorem omegaChain_trans {δ p ρ : V} (hρ : CofGtOmega ρ) :
    ∀ α, α ∈ ρ → TransSet (app (omegaChain δ p ρ) α) ∧ omega V ⊆ app (omegaChain δ p ρ) α := by
  have h0ρ : (∅ : V) ∈ ρ := hρ.1.mem_trans hρ.2.1 empty_mem_omega
  have hA := pinBase_trans δ p
  have hAp := pinBase_parts δ p
  have hbase_trans : TransSet (bin (pinBase δ p) (up (pinBase δ p) (pinTag δ p))) := by
    intro z hz w hw
    rcases mem_bin.mp hz with hzA | hzU
    · exact mem_bin.mpr (.inl (hA z hzA w hw))
    · rcases mem_up.mp hzU with rfl | rfl
      · exact mem_bin.mpr (.inl hw)
      · rcases mem_up.mp hw with rfl | rfl
        · exact mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
        · exact mem_bin.mpr (.inl hAp.2.2.1)
  have hbase_ω : omega V ⊆ bin (pinBase δ p) (up (pinBase δ p) (pinTag δ p)) :=
    fun n hn => mem_bin.mpr (.inl (hA _ hAp.2.1 n hn))
  refine hρ.1.induction
    (fun α => TransSet (app (omegaChain δ p ρ) α) ∧ omega V ⊆ app (omegaChain δ p ρ) α)
    (by definable) ?_
  intro α hα ih
  by_cases h0 : α = ∅
  · subst α; rw [omegaChain_zero hρ]; exact ⟨hbase_trans, hbase_ω⟩
  · rw [omegaChain_pos hρ.1 hα h0]
    let Y := un (repl α (app (omegaChain δ p ρ)))
    have hY_trans : TransSet Y := by
      intro z hz w hw
      obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
      obtain ⟨β, hβα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
      exact mem_un.mpr ⟨_, (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mpr ⟨β, hβα, rfl⟩,
        (ih β hβα).1 z hzu w hw⟩
    have h0α : (∅ : V) ∈ α := by
      rcases (hρ.1.mem hα).trichotomy ord_empty with h | h | h
      · exact (not_mem_empty _ h).elim
      · exact (h0 h).elim
      · exact h
    have hY_ω : omega V ⊆ Y := fun n hn =>
      mem_un.mpr ⟨_, (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mpr ⟨∅, h0α, rfl⟩,
        (ih ∅ h0α).2 n hn⟩
    exact ⟨trans_omegaClosureStep hY_trans hY_ω,
           fun n hn => mem_omegaClosureStep.mpr (.inl (hY_ω n hn))⟩

theorem omegaPinHull_trans {δ p ρ : V} (hρ : CofGtOmega ρ) : TransSet (omegaPinHull δ p ρ) := by
  intro z hz w hw
  obtain ⟨u, hu, hzu⟩ := mem_un.mp hz
  obtain ⟨α, hα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
  exact omegaChain_sub_hull hα w ((omegaChain_trans hρ α hα).1 z hzu w hw)

theorem omegaPinHull_contains {δ p ρ : V} (hρ : CofGtOmega ρ) :
    δ ∈ omegaPinHull δ p ρ ∧ omega V ∈ omegaPinHull δ p ρ ∧
    pinBase δ p ∈ omegaPinHull δ p ρ ∧ pinTag δ p ∈ omegaPinHull δ p ρ ∧
    pinCode p ∈ omegaPinHull δ p ρ ∧ p ∈ omegaPinHull δ p ρ := by
  have h0ρ : (∅ : V) ∈ ρ := hρ.1.mem_trans hρ.2.1 empty_mem_omega
  have hsub := omegaChain_sub_hull (δ := δ) (p := p) (ρ := ρ) h0ρ
  rw [omegaChain_zero hρ] at hsub
  have hAp := pinBase_parts δ p
  exact ⟨hsub _ (mem_bin.mpr (.inl hAp.1)),
         hsub _ (mem_bin.mpr (.inl hAp.2.1)),
         hsub _ (mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))),
         hsub _ (mem_bin.mpr (.inr (mem_up.mpr (.inr rfl)))),
         hsub _ (mem_bin.mpr (.inl hAp.2.2.1)),
         hsub _ (mem_bin.mpr (.inl hAp.2.2.2))⟩

theorem omegaPinHull_omegaClosed {δ p ρ : V} (hρ : CofGtOmega ρ) :
    OmegaClosed (omegaPinHull δ p ρ) := by
  intro f hf
  let lvl := fun n => first (sep ρ (fun α => app f n ∈ app (omegaChain δ p ρ) α))
  have dlvl : T₁ lvl := by unfold lvl; definable
  have hlvl_spec : ∀ n, n ∈ omega V →
      lvl n ∈ ρ ∧ app f n ∈ app (omegaChain δ p ρ) (lvl n) := by
    intro n hn
    have hm : app f n ∈ omegaPinHull δ p ρ := hf.app hn
    obtain ⟨u, hu, hfu⟩ := mem_un.mp hm
    obtain ⟨α, hα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
    have dP : D₁ (fun β => app f n ∈ app (omegaChain δ p ρ) β) := by definable
    have hne : sep ρ (fun β => app f n ∈ app (omegaChain δ p ρ) β) ≠ ∅ :=
      neEmpty_of_mem ((mem_sep dP).mpr ⟨hα, hfu⟩)
    have hmem := first_mem hρ.1 (fun _ hx => ((mem_sep dP).mp hx).1) hne
    exact (mem_sep dP).mp hmem
  let g := graph (omega V) lvl
  have hg : IsFun g (omega V) ρ := isFun_graph dlvl (fun n hn => (hlvl_spec n hn).1)
  obtain ⟨b, hb, hlt⟩ := hρ.2.2 g hg
  have hsb : succ b ∈ ρ := hρ.succ_mem hb
  have hfn_in : IsFun f (omega V) (un (repl (succ b) (app (omegaChain δ p ρ)))) := by
    refine ⟨hf.1, fun n hn => ?_⟩
    have hnb : lvl n ∈ b := by
      have h0 := hlt n hn
      rw [app_graph dlvl hn] at h0
      exact h0
    have hnsb : lvl n ∈ succ b := mem_succ.mpr (.inl hnb)
    exact mem_un.mpr ⟨_, (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mpr
      ⟨lvl n, hnsb, rfl⟩, (hlvl_spec n hn).2⟩
  have hstep : f ∈ app (omegaChain δ p ρ) (succ b) := by
    rw [omegaChain_pos hρ.1 hsb (neEmpty_of_mem (self_mem_succ b))]
    exact mem_omegaClosureStep.mpr (.inr (.inl hfn_in))
  exact omegaChain_sub_hull hsb f hstep

/-- Every transitive element of `omegaPinHull δ p ρ` lies in `pinBase δ p ∪ {pinBase δ p}`! -/
theorem omegaPinHull_trans_elems {δ p ρ : V} (hρ : CofGtOmega ρ) :
    ∀ x, x ∈ omegaPinHull δ p ρ → TransSet x → x ∈ pinBase δ p ∨ x = pinBase δ p := by
  have hA := pinBase_trans δ p
  have hAp := pinBase_parts δ p
  have hstage : ∀ α, α ∈ ρ → ∀ x, x ∈ app (omegaChain δ p ρ) α →
      TransSet x → x ∈ pinBase δ p ∨ x = pinBase δ p := by
    refine hρ.1.induction
      (fun α => ∀ x, x ∈ app (omegaChain δ p ρ) α → TransSet x →
        x ∈ pinBase δ p ∨ x = pinBase δ p)
      (by definable) ?_
    intro α hα ih x hx htx
    by_cases h0 : α = ∅
    · subst α
      rw [omegaChain_zero hρ] at hx
      rcases mem_bin.mp hx with hxA | hxU
      · exact .inl hxA
      · rcases mem_up.mp hxU with rfl | rfl
        · exact .inr rfl
        · -- `x = pinTag δ p = up A p'` is NEVER transitive!
          have hω_in_tag : omega V ∈ pinTag δ p :=
            htx (pinBase δ p) (mem_up.mpr (.inl rfl)) (omega V) hAp.2.1
          rcases mem_up.mp hω_in_tag with heq | heq
          · exact (mem_not_self (omega V) (heq ▸ hAp.2.1)).elim
          · exact (pinCode_not_ord p (heq ▸ ord_omega)).elim
    · rw [omegaChain_pos hρ.1 hα h0] at hx
      rcases mem_omegaClosureStep.mp hx with hxY | hfun | ⟨n, _, y, _, rfl⟩ | ⟨n, _, y, _, rfl⟩
      · obtain ⟨u, hu, hxu⟩ := mem_un.mp hxY
        obtain ⟨β, hβα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
        exact ih β hβα x hxu htx
      · exact (not_trans_isFun_omega hfun htx).elim
      · exact (not_trans_op htx).elim
      · exact .inl (hA _ hAp.2.1 _ (trans_up_mem_omega htx))
  intro x hx htx
  obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
  obtain ⟨α, hα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
  exact hstage α hα x hxu htx

/-- `pinTag δ p = up (pinBase δ p) (pinCode p)` is the UNIQUE element of `omegaPinHull δ p ρ`
of the form `up (pinBase δ p) v` with `v ∈ pinBase δ p` and `¬ Ord v`! -/
theorem omegaPinHull_unique_tag {δ p ρ : V} (hρ : CofGtOmega ρ) :
    ∀ x, x ∈ omegaPinHull δ p ρ →
      (∃ v, v ∈ pinBase δ p ∧ ¬ Ord v ∧ x = up (pinBase δ p) v) → x = pinTag δ p := by
  have hA := pinBase_trans δ p
  have hAp := pinBase_parts δ p
  have hstage : ∀ α, α ∈ ρ → ∀ x, x ∈ app (omegaChain δ p ρ) α →
      (∃ v, v ∈ pinBase δ p ∧ ¬ Ord v ∧ x = up (pinBase δ p) v) → x = pinTag δ p := by
    refine hρ.1.induction
      (fun α => ∀ x, x ∈ app (omegaChain δ p ρ) α →
        (∃ v, v ∈ pinBase δ p ∧ ¬ Ord v ∧ x = up (pinBase δ p) v) → x = pinTag δ p)
      (by definable) ?_
    intro α hα ih x hx ⟨v, hvA, hnv, hxv⟩
    by_cases h0 : α = ∅
    · subst α
      rw [omegaChain_zero hρ] at hx
      rcases mem_bin.mp hx with hxA | hxU
      · exact (mem_not_self (pinBase δ p) (hA x hxA _ (hxv ▸ mem_up.mpr (.inl rfl)))).elim
      · rcases mem_up.mp hxU with rfl | rfl
        · have hself : pinBase δ p ∈ up (pinBase δ p) v := mem_up.mpr (.inl rfl)
          rw [← hxv] at hself
          exact (mem_not_self (pinBase δ p) hself).elim
        · rfl
    · rw [omegaChain_pos hρ.1 hα h0] at hx
      rcases mem_omegaClosureStep.mp hx with hxY | hfun | ⟨n, hn, y, hy, rfl⟩ | ⟨n, hn, y, hy, rfl⟩
      · obtain ⟨u, hu, hxu⟩ := mem_un.mp hxY
        obtain ⟨β, hβα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
        exact ih β hβα x hxu ⟨v, hvA, hnv, hxv⟩
      · have hAf : pinBase δ p ∈ x := hxv ▸ mem_up.mpr (.inl rfl)
        obtain ⟨n, _, hAop⟩ := hfun.mem.mp hAf
        exact (not_trans_op (hAop ▸ hA)).elim
      · have hAop : pinBase δ p ∈ op n y := hxv ▸ mem_up.mpr (.inl rfl)
        rcases mem_up.mp hAop with hAu | hAu
        · have hAω : pinBase δ p ∈ omega V := hAu ▸ trans_up_mem_omega (hAu ▸ hA)
          exact (mem_asymm hAp.2.1 hAω).elim
        · have hAω : pinBase δ p ∈ omega V := hAu ▸ trans_up_mem_omega (hAu ▸ hA)
          exact (mem_asymm hAp.2.1 hAω).elim
      · have hn_in : n ∈ up (pinBase δ p) v := hxv ▸ mem_up.mpr (.inl rfl)
        rcases mem_up.mp hn_in with hna | hnv'
        · have hAω : pinBase δ p ∈ omega V := hna ▸ hn
          exact (mem_asymm hAp.2.1 hAω).elim
        · exact (hnv (hnv' ▸ ord_of_mem_omega hn)).elim
  intro x hx hex
  obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
  obtain ⟨α, hα, rfl⟩ := (mem_repl (show T₁ (app (omegaChain δ p ρ)) by definable)).mp hu
  exact hstage α hα x hxu hex

/-! ### First-order `Formula.sat` characterization of `pinBase` and `pinTag` inside `omegaPinHull` -/

def subSatF {α : Type} (x y : α) : Formula α :=
  Formula.all ((Formula.mem none (some x)).imp (Formula.mem none (some y)))

def transSatF {α : Type} (x : α) : Formula α :=
  Formula.all ((Formula.mem none (some x)).imp (subSatF none (some x)))

def ordSatF {α : Type} (x : α) : Formula α :=
  (transSatF x).and (Formula.all ((Formula.mem none (some x)).imp (transSatF none)))

def maxTransSatF : Formula Unit :=
  (transSatF ()).and (Formula.all ((transSatF none).imp (subSatF none (some ()))))

def exSat {α : Type} (a : Formula (Option α)) : Formula α :=
  (Formula.all a.neg).neg

theorem Formula.sat_ex {M : V} {α : Type} {a : Formula (Option α)} {v : α → V} :
    (exSat a).sat M v ↔ ∃ x, x ∈ M ∧ a.sat M (extendEnv v x) := by
  simp only [exSat, Formula.sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun x hx ha => hn ⟨x, hx, ha⟩
  · rintro ⟨x, hx, ha⟩ hall
    exact hall x hx ha

theorem subSatF_spec {M : V} {α : Type} (hM : TransSet M) {x y : α} {v : α → V}
    (hx : v x ∈ M) : (subSatF x y).sat M v ↔ v x ⊆ v y := by
  simp only [subSatF, Formula.sat, Formula.sat_imp, extendEnv]
  exact ⟨fun h z hz => h z (hM _ hx z hz) hz, fun h z _ hz => h z hz⟩

theorem transSatF_spec {M : V} {α : Type} (hM : TransSet M) {x : α} {v : α → V}
    (hx : v x ∈ M) : (transSatF x).sat M v ↔ TransSet (v x) := by
  simp only [transSatF, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · intro h y hy
    exact (subSatF_spec hM (hM _ hx y hy)).mp (h y (hM _ hx y hy) hy)
  · intro h y hyM hy
    exact (subSatF_spec hM hyM).mpr (h y hy)

theorem ordSatF_spec {M : V} {α : Type} (hM : TransSet M) {x : α} {v : α → V}
    (hx : v x ∈ M) : (ordSatF x).sat M v ↔ Ord (v x) := by
  simp only [ordSatF, Formula.sat, Formula.sat_imp, extendEnv]
  constructor
  · rintro ⟨ht, hall⟩
    exact ⟨(transSatF_spec hM hx).mp ht,
           fun y hy => (transSatF_spec hM (hM _ hx y hy)).mp (hall y (hM _ hx y hy) hy)⟩
  · rintro ⟨ht, hall⟩
    exact ⟨(transSatF_spec hM hx).mpr ht,
           fun y hyM hy => (transSatF_spec hM hyM).mpr (hall y hy)⟩

/-- Formula in 2 free variables `Bool` (`true = A`, `false = x`):
`∃ v ∈ A, ¬ Ord v ∧ ∀ z, (z ∈ x ↔ z = A ∨ z = v)`. -/
def pinTagSatF : Formula Bool :=
  exSat (
    (Formula.mem none (some true)).and (
      (ordSatF none).neg.and (
        Formula.all (
          (Formula.mem none (some (some false))).equiv
            ((Formula.eq none (some (some true))).or (Formula.eq none (some none)))))))

theorem pinTagSatF_spec {M : V} (hM : TransSet M) {A x : V} (hAM : A ∈ M) (hxM : x ∈ M) :
    pinTagSatF.sat M (env2 A x) ↔ ∃ v, v ∈ A ∧ ¬ Ord v ∧ x = up A v := by
  simp only [pinTagSatF, Formula.sat_ex, Formula.sat, Formula.sat_equiv, Formula.sat_or,
    extendEnv, env2]
  constructor
  · rintro ⟨v, hvM, hvA, hnv, hpair⟩
    refine ⟨v, hvA, fun ho => hnv ((ordSatF_spec hM hvM).mpr ho), ?_⟩
    apply ext; intro z; rw [mem_up]
    by_cases hzM : z ∈ M
    · exact hpair z hzM
    · constructor
      · intro hzx; exact (hzM (hM x hxM z hzx)).elim
      · rintro (rfl | rfl)
        · exact (hzM hAM).elim
        · exact (hzM hvM).elim
  · rintro ⟨v, hvA, hnv, rfl⟩
    have hvM : v ∈ M := hM A hAM v hvA
    refine ⟨v, hvM, hvA, fun ho => hnv ((ordSatF_spec hM hvM).mp ho), ?_⟩
    intro z _
    exact mem_up

/-- Every `Elementary (omegaPinHull δ p ρ) j` MUST fix `pinBase δ p`, `pinTag δ p`,
`pinCode p`, and `p`! -/
theorem Elementary.omegaPinHull_fixes {δ p ρ j : V} (hρ : CofGtOmega ρ)
    (ej : Elementary (omegaPinHull δ p ρ) j) :
    app j (pinBase δ p) = pinBase δ p ∧ app j p = p := by
  let M := omegaPinHull δ p ρ
  have hM : TransSet M := omegaPinHull_trans hρ
  have hC := omegaPinHull_contains (δ := δ) (p := p) (ρ := ρ) hρ
  have hAM : pinBase δ p ∈ M := hC.2.2.1
  have htagM : pinTag δ p ∈ M := hC.2.2.2.1
  have hpcM : pinCode p ∈ M := hC.2.2.2.2.1
  have hA_sat : maxTransSatF.sat M (fun _ => pinBase δ p) := by
    simp only [maxTransSatF, Formula.sat, Formula.sat_imp]
    refine ⟨(transSatF_spec hM hAM).mpr (pinBase_trans δ p), ?_⟩
    intro y hyM hty
    have hty' := (transSatF_spec hM hyM).mp hty
    apply (subSatF_spec hM hyM).mpr
    rcases omegaPinHull_trans_elems hρ y hyM hty' with h1 | rfl
    · exact (pinBase_trans δ p) y h1
    · exact fun _ h => h
  have hjA_sat := (ej.2 maxTransSatF (fun _ => pinBase δ p) (fun _ => hAM)).mp hA_sat
  have hjAM : app j (pinBase δ p) ∈ M := ej.1.app hAM
  simp only [maxTransSatF, Formula.sat, Formula.sat_imp] at hjA_sat
  have hjA_trans : TransSet (app j (pinBase δ p)) := (transSatF_spec hM hjAM).mp hjA_sat.1
  have hA_sub_jA : pinBase δ p ⊆ app j (pinBase δ p) :=
    (subSatF_spec hM (x := none) (y := some ())
      (v := extendEnv (fun _ => app j (pinBase δ p)) (pinBase δ p)) hAM).mp
      (hjA_sat.2 (pinBase δ p) hAM ((transSatF_spec hM hAM).mpr (pinBase_trans δ p)))
  have hjA_eq : app j (pinBase δ p) = pinBase δ p := by
    rcases omegaPinHull_trans_elems hρ _ hjAM hjA_trans with h1 | h2
    · exact (mem_not_self _ (hA_sub_jA _ h1)).elim
    · exact h2
  -- Now pin `pinTag δ p = up (pinBase δ p) (pinCode p)`.
  have htag_sat : pinTagSatF.sat M (env2 (pinBase δ p) (pinTag δ p)) :=
    (pinTagSatF_spec hM hAM htagM).mpr ⟨pinCode p, (pinBase_parts δ p).2.2.1, pinCode_not_ord p, rfl⟩
  have hjtag_sat := (ej.2 pinTagSatF (env2 (pinBase δ p) (pinTag δ p)) (env2_in hAM htagM)).mp htag_sat
  have hfun_eq : (fun i => app j (env2 (pinBase δ p) (pinTag δ p) i)) =
      env2 (pinBase δ p) (app j (pinTag δ p)) := by
    funext i; cases i <;> simp [env2, hjA_eq]
  rw [hfun_eq] at hjtag_sat
  have hjtagM : app j (pinTag δ p) ∈ M := ej.1.app htagM
  have hjtag_eq : app j (pinTag δ p) = pinTag δ p :=
    omegaPinHull_unique_tag hρ _ hjtagM ((pinTagSatF_spec hM hAM hjtagM).mp hjtag_sat)
  -- Decode `app j (pinCode p) = pinCode p` and `app j p = p` via `Fragment.unordered`.
  have frag : Fragment M j := ej.fragment hM
  have hun : up (pinBase δ p) (app j (pinCode p)) = up (pinBase δ p) (pinCode p) := by
    have h1 := frag.unordered htagM
    change app j (pinTag δ p) = up (app j (pinBase δ p)) (app j (pinCode p)) at h1
    rw [hjtag_eq, hjA_eq] at h1
    exact h1.symm
  have hjpc_eq : app j (pinCode p) = pinCode p := by
    rcases up_eq_iff_parts hun with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (mem_not_self (pinBase δ p) (h1.symm ▸ (pinBase_parts δ p).2.2.1)).elim
  -- Decode `app j (up p (up p p)) = up p (up p p)` and `app j p = p`.
  have hpp_mem : up p (up p p) ∈ M := hM _ hpcM _ (mem_up.mpr (.inl rfl))
  have h1 := frag.unordered hpcM
  change app j (pinCode p) = up (app j (up p (up p p))) (app j (up p (up p p))) at h1
  rw [hjpc_eq] at h1
  have hjpp : app j (up p (up p p)) = up p (up p p) := up_singleton_inj h1.symm
  have h2 := frag.unordered hpp_mem
  rw [hjpp] at h2
  have hp1_mem : up p p ∈ M := hM _ hpp_mem _ (mem_up.mpr (.inr rfl))
  have h3 := frag.unordered hp1_mem
  rw [h3] at h2
  rcases up_eq_iff_parts h2.symm with ⟨hp_eq, _⟩ | ⟨hbad1, hbad2⟩
  · exact ⟨hjA_eq, hp_eq⟩
  · have hmem1 : p ∈ app j p := by
      have hm : p ∈ up p p := mem_up.mpr (.inl rfl)
      rw [← hbad1] at hm
      exact hm
    have hmem2 : app j p ∈ p := by
      have hm : app j p ∈ up (app j p) (app j p) := mem_up.mpr (.inl rfl)
      rw [hbad2] at hm
      exact hm
    exact (mem_asymm hmem1 hmem2).elim

/-- **Theorem 5 (Pure-`ZF` Refutation of `ω`-Closed Proto-Berkeley)**:
Assuming a single ordinal `ρ` of cofinality `> ω` exists (e.g. `ω₁` regular, or any `rBC`),
NO ordinal `δ` can be `ω`-Closed Proto-Berkeley! -/
theorem no_omegaClosed_proto_berkeley {ρ : V} (hρ : CofGtOmega ρ) :
    ¬ ∃ δ : V, OmegaClosedProtoBerkeley δ := by
  rintro ⟨δ, oδ, hδ⟩
  have obtain_ctrl : ∀ {P : V → Prop}, Control P → ∃ j c, CriticalAt j c ∧ c ∈ δ ∧ P j := by
    intro P ⟨p, hp⟩
    let M := omegaPinHull δ p ρ
    have hM := omegaPinHull_trans (δ := δ) (p := p) hρ
    have hC := omegaPinHull_contains (δ := δ) (p := p) hρ
    have hOC := omegaPinHull_omegaClosed (δ := δ) (p := p) hρ
    obtain ⟨j, c, ej, cp, hc⟩ := hδ M hM hC.1 hOC
    have hfix := (ej.omegaPinHull_fixes hρ).2
    exact ⟨j, c, cp, hc, hp hM (ej.fragment hM) hC.2.2.2.2.2 hfix⟩
  apply no_twoCall_proto (V := V)
  refine ⟨δ, ⟨oδ, ?_⟩, ?_⟩
  · obtain ⟨j, c, cp, hc, hreq⟩ := obtain_ctrl (control_call1 δ)
    exact ⟨j, c, cp, hc, hreq⟩
  · intro h s _ _ _ _ _
    have ctrl := ((control_lower (succ h) (localRecord (succ h))).and
      (control_fixed h)).and (control_fixed s)
    obtain ⟨q, c, cp, hc, ⟨m, eqh⟩, eqs⟩ := obtain_ctrl ctrl
    exact ⟨q, c, cp, hc, m, eqh, eqs⟩

/-! ### Finite Successor-Tower Cliff (`iterSucc n N`) -/

/-- `n`-fold transitive successor extension `N ↦ N ∪ {N}` (finite constructible/successor tower). -/
def iterSucc : Nat → V → V
  | 0, N => N
  | n + 1, N => succ (iterSucc n N)

theorem trans_iterSucc {N : V} (hN : TransSet N) (n : Nat) : TransSet (iterSucc n N) := by
  induction n with
  | zero => exact hN
  | succ k ih =>
    intro x hx y hy
    rcases mem_succ.mp hx with hx' | rfl
    · exact mem_succ.mpr (.inl (ih x hx' y hy))
    · exact mem_succ.mpr (.inl hy)

theorem sub_iterSucc (N : V) (n : Nat) : N ⊆ iterSucc n N := by
  induction n with
  | zero => exact fun _ h => h
  | succ k ih => exact fun x hx => mem_succ.mpr (.inl (ih x hx))

/-- Formula in 2 free variables `Bool` (`true = A`, `false = x`):
`x ∈ A ∧ ∀ y ∈ A, x ∉ y` (i.e. `x` is an `∈`-maximal element of `A`). -/
def topInSatF : Formula Bool :=
  (Formula.mem false true).and
    (Formula.all ((Formula.mem none (some true)).imp (.neg (Formula.mem (some false) none))))

theorem topInSatF_spec {M A x : V} (hM : TransSet M) (hAM : A ∈ M) :
    topInSatF.sat M (env2 A x) ↔ x ∈ A ∧ Top A x := by
  simp only [topInSatF, Formula.sat, Formula.sat_imp, extendEnv, env2, Top]
  exact ⟨fun ⟨hx, ht⟩ => ⟨hx, fun y hy => ht y (hM A hAM y hy) hy⟩,
         fun ⟨hx, ht⟩ => ⟨hx, fun y _ hy => ht y hy⟩⟩

/-- Every `Elementary (iterSucc (k + 1) N) j` fixes `iterSucc m N` for all `m ≤ k`,
in particular `app j N = N`. -/
theorem Elementary.iterSucc_fixes {N j : V} (hN : TransSet N) (k : Nat)
    (ej : Elementary (iterSucc (k + 1) N) j) :
    N ∈ iterSucc (k + 1) N ∧ app j N = N := by
  have hM : TransSet (iterSucc (k + 1) N) := trans_iterSucc hN (k + 1)
  have fj : Fragment (iterSucc (k + 1) N) j := ej.fragment hM
  have htop_uniq : ∀ (m : Nat) (x : V), x ∈ iterSucc (m + 1) N →
      Top (iterSucc (m + 1) N) x → x = iterSucc m N := by
    intro m x hx ht
    rcases mem_succ.mp hx with hx' | rfl
    · exact (ht (iterSucc m N) (self_mem_succ _) hx').elim
    · rfl
  have htop_is : ∀ (m : Nat), Top (iterSucc (m + 1) N) (iterSucc m N) := by
    intro m y hy hmem
    rcases mem_succ.mp hy with hy' | rfl
    · exact mem_not_self (iterSucc m N) (trans_iterSucc hN m y hy' (iterSucc m N) hmem)
    · exact mem_not_self _ hmem
  have hdown : ∀ d : Nat, d ≤ k →
      iterSucc (k - d) N ∈ iterSucc (k + 1) N ∧
      app j (iterSucc (k - d) N) = iterSucc (k - d) N := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      refine ⟨self_mem_succ _, ?_⟩
      exact htop_uniq k _ (fj.selfMap.app (self_mem_succ _))
        (fj.top (self_mem_succ _) (htop_is k))
    | succ d' ih =>
      have hd' : d' ≤ k := by omega
      obtain ⟨hprev_in, hprev_fix⟩ := ih hd'
      have hstep_eq : k - d' = (k - (d' + 1)) + 1 := by omega
      rw [hstep_eq] at hprev_in hprev_fix
      let m := k - (d' + 1)
      have hm_in : iterSucc m N ∈ iterSucc (k + 1) N :=
        hM _ hprev_in _ (self_mem_succ _)
      refine ⟨hm_in, ?_⟩
      have hsat : topInSatF.sat (iterSucc (k + 1) N) (env2 (iterSucc (m + 1) N) (iterSucc m N)) :=
        (topInSatF_spec hM hprev_in).mpr ⟨self_mem_succ _, htop_is m⟩
      have hjsat := (ej.2 topInSatF _ (env2_in hprev_in hm_in)).mp hsat
      have hfun : (fun i => app j (env2 (iterSucc (m + 1) N) (iterSucc m N) i)) =
          env2 (iterSucc (m + 1) N) (app j (iterSucc m N)) := by
        funext i; cases i with
        | false => rfl
        | true => exact hprev_fix
      rw [hfun] at hjsat
      obtain ⟨hjin, hjtop⟩ := (topInSatF_spec hM hprev_in).mp hjsat
      exact htop_uniq m _ hjin hjtop
  have h0 := hdown k (Nat.le_refl k)
  rw [Nat.sub_self] at h0
  exact h0

/-- For any fixed finite `n : Nat`, restricting Proto-Berkeley strictly to `n`-fold
transitive successor extensions `iterSucc n N` is STILL refuted in pure `ZF`! -/
def IterSuccProtoBerkeley (n : Nat) (δ : V) : Prop :=
  Ord δ ∧ ∀ N, TransSet N → δ ∈ N →
    ∃ j c, Elementary (iterSucc n N) j ∧ CriticalAt j c ∧ c ∈ δ

theorem no_iterSucc_proto_berkeley (n : Nat) : ¬ ∃ δ : V, IterSuccProtoBerkeley n δ := by
  rintro ⟨δ, oδ, hδ⟩
  cases n with
  | zero =>
    exact no_proto_berkeley δ ⟨oδ, fun M hM hd => hδ M hM hd⟩
  | succ k =>
    -- Every `Elementary (iterSucc (k + 1) N) j` fixes `N`, hence restricts to `Fragment N (j ↾ N)`!
    apply no_weak_proto δ
    refine ⟨oδ, fun N hN hd => ?_⟩
    obtain ⟨j, c, ej, cp, hc⟩ := hδ N hN hd
    have hM := trans_iterSucc hN (k + 1)
    have fj : Fragment (iterSucc (k + 1) N) j := ej.fragment hM
    obtain ⟨hNM, hjN⟩ := ej.iterSucc_fixes hN k
    let jN := graph N (app j)
    have dj : T₁ (app j) := by definable
    have hcl : ∀ x, x ∈ N → app j x ∈ N := by
      intro x hx
      rw [← hjN]
      exact (fj.preserves (hM N hNM x hx) hNM).mp hx
    have evN : ∀ x, x ∈ N → app jN x = app j x := fun _ hx => app_graph dj hx
    have fjN : Fragment N jN := by
      refine ⟨isFun_graph dj hcl, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        rw [evN x hx, evN y hy]
        exact fj.preserves (hM N hNM x hx) (hM N hNM y hy)
      · intro x y hx hy
        rw [evN x hx, evN y hy]
        exact fj.injective (hM N hNM x hx) (hM N hNM y hy)
      · intro x hx htop
        rw [evN x hx]
        have hsat : topInSatF.sat (iterSucc (k + 1) N) (env2 N x) :=
          (topInSatF_spec hM hNM).mpr ⟨hx, htop⟩
        have hjsat := (ej.2 topInSatF _ (env2_in hNM (hM N hNM x hx))).mp hsat
        have hfun : (fun i => app j (env2 N x i)) = env2 N (app j x) := by
          funext i; cases i <;> simp [env2, hjN]
        rw [hfun] at hjsat
        exact ((topInSatF_spec hM hNM).mp hjsat).2
      · intro x y hxy
        obtain ⟨hx, hy⟩ := up_parts hN hxy
        rw [evN _ hxy, evN x hx, evN y hy]
        exact fj.unordered (hM N hNM _ hxy)
    have hcN : c ∈ N := hN δ hd c hc
    have cpN : CriticalAt jN c :=
      ⟨cp.1, by rw [evN c hcN]; exact cp.2.1,
       fun x hx => by rw [evN x (hN c hcN x hx)]; exact cp.2.2 x hx⟩
    exact ⟨jN, c, fjN, cpN, hc, trivial⟩

/-! ## Section 3: Explicit Non-Vacuity & Non-Degeneracy Audit -/

/-- Non-vacuity: given `CofGtOmega ρ`, `omegaPinHull δ p ρ` is transitive, contains `δ`,
is `ω`-closed, and admits the identity elementary self-embedding. -/
theorem omegaClosed_nonvacuity {ρ δ p : V} (hρ : CofGtOmega ρ) :
    TransSet (omegaPinHull δ p ρ) ∧ δ ∈ omegaPinHull δ p ρ ∧
    OmegaClosed (omegaPinHull δ p ρ) ∧
    Elementary (omegaPinHull δ p ρ) (graph (omegaPinHull δ p ρ) (fun x => x)) :=
  ⟨omegaPinHull_trans hρ, (omegaPinHull_contains hρ).1, omegaPinHull_omegaClosed hρ,
   Elementary.id_self _⟩

/-- Non-degeneracy 1: ANY critical point `c ∈ M` of `Elementary M j` (with `M` transitive
and `omega V ∈ M`) satisfies `omega V ∈ c` (cannot be finite or equal to `ω`!). -/
theorem Elementary.crit_gt_omega {M j c : V} (hM : TransSet M)
    (hω : omega V ∈ M) (ej : Elementary M j) (cp : CriticalAt j c) (_hc : c ∈ M) :
    omega V ∈ c := by
  have fj : Fragment M j := ej.fragment hM
  -- 1. `app j ∅ = ∅`
  have h0M : (∅ : V) ∈ M := hM _ hω _ empty_mem_omega
  have h0_sat : (Formula.all (.neg (.mem none (some ())))).sat M (fun _ => (∅ : V)) := by
    intro z _ hz; exact not_mem_empty z hz
  have hj0_sat := (ej.2 (Formula.all (.neg (.mem none (some ())))) (fun _ => (∅ : V))
    (fun _ => h0M)).mp h0_sat
  have hj0 : app j ∅ = ∅ := by
    apply ext; intro z
    exact ⟨fun hz => (hj0_sat z (hM _ (ej.1.app h0M) z hz) hz).elim,
           fun hz => (not_mem_empty z hz).elim⟩
  -- 2. `app j (succ x) = succ (app j x)` whenever `succ x ∈ M`.
  have hsucc : ∀ x, succ x ∈ M → app j (succ x) = succ (app j x) := by
    intro x hsxM
    have hxM : x ∈ M := hM _ hsxM x (self_mem_succ x)
    let φ : Formula Bool :=
      Formula.all ((Formula.mem none (some false)).equiv
        ((Formula.mem none (some true)).or (Formula.eq none (some true))))
    have hsat : φ.sat M (env2 x (succ x)) := by
      simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2]
      intro z _; exact mem_succ
    have hjsat := (ej.2 φ (env2 x (succ x)) (env2_in hxM hsxM)).mp hsat
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2] at hjsat
    apply ext; intro z; rw [mem_succ]
    by_cases hzM : z ∈ M
    · exact hjsat z hzM
    · constructor
      · intro hz; exact (hzM (hM _ (ej.1.app hsxM) z hz)).elim
      · rintro (hz | rfl)
        · exact (hzM (hM _ (ej.1.app hxM) z hz)).elim
        · exact (hzM (ej.1.app hxM)).elim
  -- 3. By `omega_induction`, `app j n = n` for all `n ∈ omega V`.
  have hfix_n : ∀ n, n ∈ omega V → app j n = n := by
    apply omega_induction (fun n => app j n = n) (by definable) hj0
    intro n hn ih
    rw [hsucc n (hM _ hω _ (succ_mem_omega hn)), ih]
  -- 4. `app j (omega V) = omega V`: `omega V` is the unique element satisfying
  -- `∅ ∈ w ∧ (∀ n ∈ w, succ n ∈ w) ∧ ∀ n ∈ w, n = ∅ ∨ ∃ k ∈ w, n = succ k`?
  -- Even simpler: `app j (omega V)` is a transitive set of ordinals containing `omega V`,
  -- AND `∀ n ∈ omega V, n = ∅ ∨ ∃ k ∈ omega V, n = succ k` transfers to `app j (omega V)`!
  -- Wait: if `omega V ∈ app j (omega V)`, then `omega V` would be `∅` or `succ k` (impossible)!
  have hω_prop : ∀ n, n ∈ omega V → n = ∅ ∨ ∃ k, k ∈ omega V ∧ n = succ k :=
    fun _ hn => omega_zero_or_succ hn
  -- Express `Ord x ∧ (∀ n ∈ x, n = ∅ ∨ ∃ k ∈ x, n = succ k)` as a `Formula Unit`!
  let isEmptyF : {α : Type} → α → Formula α := fun a =>
    Formula.all (.neg (.mem none (some a)))
  let isSuccOfF : {α : Type} → α → α → Formula α := fun a b =>
    Formula.all ((Formula.mem none (some b)).equiv
      ((Formula.mem none (some a)).or (Formula.eq none (some a))))
  let ωCharF : Formula Unit :=
    (ordSatF ()).and (Formula.all ((Formula.mem none (some ())).imp
      ((isEmptyF none).or (exSat ((Formula.mem none (some (some ()))).and
        (isSuccOfF none (some none)))))))
  have hω_sat : ωCharF.sat M (fun _ => omega V) := by
    simp only [ωCharF, Formula.sat, Formula.sat_imp, Formula.sat_or, Formula.sat_ex,
      isEmptyF, isSuccOfF, Formula.sat_equiv, extendEnv]
    refine ⟨(ordSatF_spec hM hω).mpr ord_omega, ?_⟩
    intro n _ hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · left; intro z _ hz; exact not_mem_empty z hz
    · right; refine ⟨k, hM _ hω k hk, hk, fun z _ => mem_succ⟩
  have hjω_sat := (ej.2 ωCharF (fun _ => omega V) (fun _ => hω)).mp hω_sat
  have hjωM : app j (omega V) ∈ M := ej.1.app hω
  simp only [ωCharF, Formula.sat, Formula.sat_imp, Formula.sat_or, Formula.sat_ex,
    isEmptyF, isSuccOfF, Formula.sat_equiv, extendEnv] at hjω_sat
  have hjω_ord : Ord (app j (omega V)) := (ordSatF_spec hM hjωM).mp hjω_sat.1
  have hω_sub_jω : omega V ⊆ app j (omega V) := by
    intro n hn
    have h1 := (fj.preserves (hM _ hω n hn) hω).mp hn
    rwa [hfix_n n hn] at h1
  have hjω_eq : app j (omega V) = omega V := by
    rcases ord_omega.trichotomy hjω_ord with hlt | heq | hgt
    · -- If `omega V ∈ app j (omega V)`, then `omega V = ∅` or `omega V = succ k`!
      rcases hjω_sat.2 (omega V) hω hlt with h0' | ⟨k, hkM, _, hsk⟩
      · exact (h0' ∅ h0M empty_mem_omega).elim
      · have heq_succ : omega V = succ k := by
          apply ext; intro z; rw [mem_succ]
          by_cases hzM : z ∈ M
          · exact hsk z hzM
          · constructor
            · intro hz; exact (hzM (hM _ hω z hz)).elim
            · rintro (hz | rfl)
              · exact (hzM (hM _ hkM z hz)).elim
              · exact (hzM hkM).elim
        have hkω : k ∈ omega V := heq_succ ▸ self_mem_succ k
        exact (mem_not_self (omega V) (heq_succ.symm ▸ succ_mem_omega hkω)).elim
    · exact heq.symm
    · exact (mem_not_self _ (hω_sub_jω _ hgt)).elim
  -- Since `app j` fixes every `n ∈ omega V` and fixes `omega V`, while `app j c ≠ c`,
  -- trichotomy on ordinals forces `omega V ∈ c`!
  rcases ord_omega.trichotomy cp.1 with hlt | heq | hgt
  · exact hlt
  · exact (cp.2.1 (heq ▸ hjω_eq)).elim
  · exact (cp.2.1 (hfix_n c hgt)).elim

/-- Non-degeneracy 2: ANY critical point `c ∈ M` of `Elementary M j` (with `M` transitive
and `omega V ∈ M`) is a LIMIT ordinal (`∀ x ∈ c, succ x ∈ c`). -/
theorem Elementary.crit_is_limit {M j c : V} (hM : TransSet M)
    (hω : omega V ∈ M) (ej : Elementary M j) (cp : CriticalAt j c) (hc : c ∈ M) :
    ∀ x, x ∈ c → succ x ∈ c := by
  have hωc : omega V ∈ c := ej.crit_gt_omega hM hω cp hc
  intro x hx
  have hx_ord : Ord x := cp.1.mem hx
  have hxs_sub : succ x ⊆ c := by
    intro z hz
    rcases mem_succ.mp hz with h | rfl
    · exact cp.1.mem_trans hx h
    · exact hx
  rcases hx_ord.succ.trichotomy cp.1 with hlt | heq | hgt
  · exact hlt
  · -- If `c = succ x`, then since `x ∈ c` is fixed by `j`, `app j c = succ (app j x) = succ x = c`!
    have hxM : x ∈ M := hM c hc x hx
    let φ : Formula Bool :=
      Formula.all ((Formula.mem none (some false)).equiv
        ((Formula.mem none (some true)).or (Formula.eq none (some true))))
    have hsat : φ.sat M (env2 x c) := by
      simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2]
      intro z _; rw [← heq]; exact mem_succ
    have hjsat := (ej.2 φ (env2 x c) (env2_in hxM hc)).mp hsat
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2] at hjsat
    have hjx : app j x = x := cp.2.2 x hx
    have hjc : app j c = c := by
      apply ext; intro z
      have hzc : z ∈ c ↔ z ∈ x ∨ z = x := by rw [← heq]; exact mem_succ
      rw [hzc]
      by_cases hzM : z ∈ M
      · have h1 := hjsat z hzM
        rw [hjx] at h1
        exact h1
      · constructor
        · intro hz; exact (hzM (hM _ (ej.1.app hc) z hz)).elim
        · rintro (hz | rfl)
          · exact (hzM (hM x hxM z hz)).elim
          · exact (hzM hxM).elim
    exact (cp.2.1 hjc).elim
  · exact (mem_not_self c (hxs_sub c hgt)).elim

/-- Non-degeneracy 3: ANY critical point `c ∈ M` of `Elementary M j` (with `M` transitive
and every surjection `g : a ↠ c` for `a ∈ c` belonging to `M`) is a genuine `Cardinal c`
(explicitly impossible for `ω + ω` or any non-cardinal in `V = L`!). -/
theorem Elementary.crit_is_cardinal {M j c : V} (hM : TransSet M)
    (ej : Elementary M j) (cp : CriticalAt j c) (hc : c ∈ M)
    (hsurj : ∀ a, a ∈ c → ∀ g, Onto g a c → g ∈ M) :
    Cardinal c := by
  have fj : Fragment M j := ej.fragment hM
  refine ⟨cp.1, fun a ha g hg => ?_⟩
  have haM : a ∈ M := hM c hc a ha
  have hgM : g ∈ M := hsurj a ha g hg
  let pairSat : {α : Type} → α → α → α → Formula α := fun u v w =>
    Formula.all ((Formula.mem none (some w)).equiv
      ((Formula.eq none (some u)).or (Formula.eq none (some v))))
  let opSat : {α : Type} → α → α → α → Formula α := fun u v w =>
    exSat (exSat (
      (pairSat (some (some u)) (some (some u)) (some none)).and (
        (pairSat (some (some u)) (some (some v)) none).and
        (pairSat (some none) none (some (some w))))))
  let ontoSat : Formula (Fin 3) :=
    Formula.all ((Formula.mem none (some 2)).imp
      (exSat ((Formula.mem none (some (some 1))).and
        (exSat ((Formula.mem none (some (some (some 0)))).and
          (opSat (some none) (some (some none)) none))))))
  let v : Fin 3 → V := fun i => match i with | 0 => g | 1 => a | 2 => c
  have hv : ∀ i, v i ∈ M := fun i => match i with
    | ⟨0, _⟩ => hgM
    | ⟨1, _⟩ => haM
    | ⟨2, _⟩ => hc
  have hpair_iff : ∀ {α : Type} (e : α → V) (u v' w : α),
      e u ∈ M → e v' ∈ M → e w ∈ M →
      ((pairSat u v' w).sat M e ↔ e w = up (e u) (e v')) := by
    intro α e u v' w hu hv' hw
    simp only [pairSat, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv]
    constructor
    · intro h; apply ext; intro z; rw [mem_up]
      by_cases hzM : z ∈ M
      · exact h z hzM
      · constructor
        · intro hz; exact (hzM (hM _ hw z hz)).elim
        · rintro (rfl | rfl)
          · exact (hzM hu).elim
          · exact (hzM hv').elim
    · intro h z _; rw [h]; exact mem_up
  have hop_iff : ∀ {α : Type} (e : α → V) (u v' w : α),
      e u ∈ M → e v' ∈ M → e w ∈ M →
      ((opSat u v' w).sat M e ↔ e w = op (e u) (e v')) := by
    intro α e u v' w hu hv' hw
    simp only [opSat, Formula.sat_ex, Formula.sat]
    constructor
    · rintro ⟨s1, hs1M, s2, hs2M, h1, h2, h3⟩
      let e2 := extendEnv (extendEnv e s1) s2
      have hs1 : s1 = up (e u) (e u) :=
        (hpair_iff e2 (some (some u)) (some (some u)) (some none) hu hu hs1M).mp h1
      have hs2 : s2 = up (e u) (e v') :=
        (hpair_iff e2 (some (some u)) (some (some v')) none hu hv' hs2M).mp h2
      have h3' : e w = up s1 s2 :=
        (hpair_iff e2 (some none) none (some (some w)) hs1M hs2M hw).mp h3
      rw [h3', hs1, hs2]; rfl
    · intro h
      have hs1M : up (e u) (e u) ∈ M := hM _ hw _ (h ▸ mem_up.mpr (.inl rfl))
      have hs2M : up (e u) (e v') ∈ M := hM _ hw _ (h ▸ mem_up.mpr (.inr rfl))
      let e2 := extendEnv (extendEnv e (up (e u) (e u))) (up (e u) (e v'))
      refine ⟨up (e u) (e u), hs1M, up (e u) (e v'), hs2M,
        (hpair_iff e2 (some (some u)) (some (some u)) (some none) hu hu hs1M).mpr rfl,
        (hpair_iff e2 (some (some u)) (some (some v')) none hu hv' hs2M).mpr rfl,
        (hpair_iff e2 (some none) none (some (some w)) hs1M hs2M hw).mpr h⟩
  have hsat : ontoSat.sat M v := by
    simp only [ontoSat, Formula.sat, Formula.sat_imp, Formula.sat_ex, extendEnv, v]
    intro y hyM hyc
    obtain ⟨x, hxa, rfl⟩ := hg.2 y hyc
    have hxM : x ∈ M := hM a haM x hxa
    have hpx : op x (app g x) ∈ g := hg.1.op_mem.mpr ⟨hxa, rfl⟩
    have hpxM : op x (app g x) ∈ M := hM g hgM _ hpx
    refine ⟨x, hxM, hxa, op x (app g x), hpxM, hpx, ?_⟩
    exact (hop_iff (extendEnv (extendEnv (extendEnv v (app g x)) x) (op x (app g x)))
      (some none) (some (some none)) none hxM hyM hpxM).mpr rfl
  have hjsat := (ej.2 ontoSat v hv).mp hsat
  simp only [ontoSat, Formula.sat, Formula.sat_imp, Formula.sat_ex, extendEnv, v] at hjsat
  have hjcM : app j c ∈ M := ej.1.app hc
  have hjc_ord : Ord (app j c) :=
    (ordSatF_spec hM hjcM).mp ((ej.2 (ordSatF ()) (fun _ => c) (fun _ => hc)).mp
      ((ordSatF_spec hM hc).mpr cp.1))
  have hc_sub_jc : c ⊆ app j c := by
    intro x hx
    have h1 := (fj.preserves (hM c hc x hx) hc).mp hx
    rwa [cp.2.2 x hx] at h1
  have hc_in_jc : c ∈ app j c := cp.1.mem_of_subset_ne hjc_ord hc_sub_jc (Ne.symm cp.2.1)
  obtain ⟨x, hxM, hxa', p, hpM, hpg, hp_op⟩ := hjsat c hc hc_in_jc
  have hja : app j a = a := cp.2.2 a ha
  rw [hja] at hxa'
  have hpop : p = op x c :=
    (hop_iff (extendEnv (extendEnv (extendEnv (fun i => app j (v i)) c) x) p)
      (some none) (some (some none)) none hxM hc hpM).mp hp_op
  rw [hpop] at hpg
  have hxc : x ∈ c := cp.1.mem_trans ha hxa'
  have hjx : app j x = x := cp.2.2 x hxc
  have hgx_c : app g x ∈ c := hg.1.app hxa'
  have hjgx : app j (app g x) = app g x := cp.2.2 _ hgx_c
  have hop_in_g : op x (app g x) ∈ g := hg.1.op_mem.mpr ⟨hxa', rfl⟩
  have hop_in_M : op x (app g x) ∈ M := hM g hgM _ hop_in_g
  have hop_in_jg : op x (app g x) ∈ app j g := by
    have h1 := (fj.preserves hop_in_M hgM).mp hop_in_g
    rw [fj.op_map hM hop_in_M, hjx, hjgx] at h1
    exact h1
  let funUniqSat : Formula Unit :=
    Formula.all (Formula.all (Formula.all (Formula.all (Formula.all (
      ((Formula.mem (some none) (some (some (some (some (some ())))))).and
        ((Formula.mem none (some (some (some (some (some ())))))).and
          ((opSat (some (some (some (some none)))) (some (some (some none))) (some none)).and
            (opSat (some (some (some (some none)))) (some (some none)) none)))).imp
      (Formula.eq (some (some (some none))) (some (some none))))))))
  have hfun_sat : funUniqSat.sat M (fun _ => g) := by
    simp only [funUniqSat, Formula.sat, Formula.sat_imp, extendEnv]
    intro u huM y1 hy1M y2 hy2M p1 hp1M p2 hp2M ⟨hp1g, hp2g, h1, h2⟩
    let env := extendEnv (extendEnv (extendEnv (extendEnv (extendEnv (fun _ : Unit => g) u) y1) y2) p1) p2
    have h1' : p1 = op u y1 :=
      (hop_iff env (some (some (some (some none)))) (some (some (some none))) (some none) huM hy1M hp1M).mp h1
    have h2' : p2 = op u y2 :=
      (hop_iff env (some (some (some (some none)))) (some (some none)) none huM hy2M hp2M).mp h2
    rw [h1'] at hp1g; rw [h2'] at hp2g
    exact ((hg.1.op_mem.mp hp1g).2).trans ((hg.1.op_mem.mp hp2g).2).symm
  have hjfun_sat := (ej.2 funUniqSat (fun _ => g) (fun _ => hgM)).mp hfun_sat
  simp only [funUniqSat, Formula.sat, Formula.sat_imp, extendEnv] at hjfun_sat
  have hpgM : op x c ∈ M := hM _ (ej.1.app hgM) _ hpg
  let jenv := extendEnv (extendEnv (extendEnv (extendEnv (extendEnv (fun _ : Unit => app j g) x) c) (app g x)) (op x c)) (op x (app g x))
  have hce : c = app g x :=
    hjfun_sat x hxM c hc (app g x) (hM c hc _ hgx_c)
      (op x c) hpgM
      (op x (app g x)) hop_in_M
      ⟨hpg, hop_in_jg,
       (hop_iff jenv (some (some (some (some none)))) (some (some (some none))) (some none) hxM hc hpgM).mpr rfl,
       (hop_iff jenv (some (some (some (some none)))) (some (some none)) none hxM (hM c hc _ hgx_c) hop_in_M).mpr rfl⟩
  exact mem_not_self c (hce ▸ hgx_c)

end
end Bk
