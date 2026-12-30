import VModelDefinability
import DownwardBarrierCore

/-!
# Theorem 3B: Exact Razor-Sharp `V_{κ+1}` vs `V_{κ+2}` Cliff at Every 1-Extendible Cardinal

This module formalizes in pure `ZF` (`Bk.ZF V`):
1. `no_1extendible_TR2`: No 1-extendible cardinal `κ` (`p : V_{κ+1} ≺ V_{H+1}`, `crit(p) = κ`)
   satisfies 2nd-order `TR2Minus κ` (`∀ S ⊆ P(κ), ∃ q : V_κ ≺ V_κ` with `crit(q) < κ` and
   `∀ A ⊆ κ, A ∈ S ↔ q^+(A) ∈ S`).
2. `no_1extendible_P2_fixing`: A fortiori, no 1-extendible cardinal `κ` satisfies `P2Fixing κ`
   (`∀ S ⊆ P(κ), ∃ q : V_{κ+2} ≺ V_{κ+2}` with `crit(q) < κ`, `q(κ) = κ`, and `q(S) = S`).
3. `oneExtendible_nondegeneracy`: Every 1-extendible cardinal `κ` satisfies `ClosedRank κ`,
   `Thin κ`, `Cardinal κ`, and `omega V ∈ κ`, and every critical point of `Elementary (vRank κ) q`
   is an uncountable limit `Cardinal` (ruling out any `V = L` / `ω + ω` degeneracy).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

/-! ## Section 1: `SmallTests`, `SmallRespects`, `SmallRowGood`, and `smallRecord` -/

def SmallTests (k t : V) : Prop :=
  Thin k →
  (∀ D, D ∈ KW k k →
    MoveLaws t k D ∧ app t D ∈ KW k k ∧
    app t (app (kRank k k) D) = app (kRank k k) (app t D)) ∧
  (∀ s, ListAt k s →
    (∀ n, n ∈ omega V → app t (app s n) = app s n) → app t s = s)

def SmallRespects (G k t : V) : Prop :=
  ∀ s, ListAt k s → app t s = s →
    ∀ R, op k R ∈ G → ∀ x, op s x ∈ R → x ∈ k → app t x = x

def SmallRowGood (h G t : V) : Prop :=
  IsFun t (vRank h) (vRank h) ∧
  (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) ∧
  (ClosedRank h → ∀ k, k ∈ h → app t k = k → SmallTests k t ∧ SmallRespects G k t)

def smallRowMoves (h G s : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (vRank h) (vRank h) ∧
    SmallRowGood h G t ∧ Pass h s t ∧ app t x ≠ x)

def smallMakeRow (h G : V) : V :=
  graph (funcs (omega V) (pow (pow h))) (fun s =>
    ifSet (smallRowMoves h G s ≠ ∅) (first (smallRowMoves h G s)) h)

def smallRecord (θ : V) : V :=
  recGraph θ (fun x y => x ∈ y) smallMakeRow

private theorem isVModel_trans (M : V) (h : IsVModel M) : TransSet M := h.trans
private theorem isVModel_sub (M : V) (h : IsVModel M) (x y : V) : x ∈ M → y ⊆ x → y ∈ M := h.sub_closed

section Definability
variable {Γ : Ctx V} {h k G s t θ : Γ.I → V}

theorem ClosedRank_df (dh : DT Γ h) : DP Γ (fun i => ClosedRank (h i)) := by
  have h1 : ∀ x : V, ClosedRank x ↔
      Ord x ∧ omega V ∈ x ∧ (∀ α, α ∈ x → succ α ∈ x) ∧
      (∀ u, u ∈ vRank x → ∀ s, s ⊆ u → ∀ g, ¬ Onto g s x) :=
    fun _ => ⟨fun c => ⟨c.1, c.2, c.3, c.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  refine DP.congr ?_ (fun i => (h1 (h i)).symm)
  definable

theorem SmallTests_df (dk : DT Γ k) (dt : DT Γ t) : DP Γ (fun i => SmallTests (k i) (t i)) := by
  unfold SmallTests; definable

theorem SmallRespects_df (dG : DT Γ G) (dk : DT Γ k) (dt : DT Γ t) :
    DP Γ (fun i => SmallRespects (G i) (k i) (t i)) := by
  unfold SmallRespects; definable

theorem SmallRowGood_df (dh : DT Γ h) (dG : DT Γ G) (dt : DT Γ t) :
    DP Γ (fun i => SmallRowGood (h i) (G i) (t i)) := by
  unfold SmallRowGood; definable

theorem smallRowMoves_df (dh : DT Γ h) (dG : DT Γ G) (ds : DT Γ s) :
    DT Γ (fun i => smallRowMoves (h i) (G i) (s i)) := by
  unfold smallRowMoves; definable

theorem smallMakeRow_df (dh : DT Γ h) (dG : DT Γ G) :
    DT Γ (fun i => smallMakeRow (h i) (G i)) := by
  unfold smallMakeRow; definable

theorem smallRecord_df (dθ : DT Γ θ) : DT Γ (fun i => smallRecord (θ i)) := by
  unfold smallRecord
  exact recGraph_df dθ (by definable) (smallMakeRow_df DT.last.old .last)

end Definability

theorem mem_smallRowMoves {h G s x : V} :
    x ∈ smallRowMoves h G s ↔ x ∈ h ∧
      ∃ t, t ∈ funcs (vRank h) (vRank h) ∧ SmallRowGood h G t ∧ Pass h s t ∧ app t x ≠ x :=
  mem_sep (by definable)

theorem SmallRowGood.agree {h G H t : V}
    (he : ∀ k, k ∈ h → ∀ R, op k R ∈ G ↔ op k R ∈ H)
    (hg : SmallRowGood h G t) : SmallRowGood h H t := by
  refine ⟨hg.1, hg.2.1, fun ch k hk e => ?_⟩
  have r := hg.2.2 ch k hk e
  refine ⟨r.1, fun s hs hts R hR x hx hxk => r.2 s hs hts R ((he k hk R).mpr hR) x hx hxk⟩

theorem smallMakeRow_agree {h G H : V}
    (he : ∀ k, k ∈ h → ∀ R, op k R ∈ G ↔ op k R ∈ H) :
    smallMakeRow h G = smallMakeRow h H := by
  have hmv : ∀ s, smallRowMoves h G s = smallRowMoves h H s := by
    intro s; apply ext; intro x
    rw [mem_smallRowMoves, mem_smallRowMoves]
    exact and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => and_congr_left fun _ =>
        ⟨SmallRowGood.agree he, SmallRowGood.agree (fun k hk R => (he k hk R).symm)⟩
  unfold smallMakeRow
  exact congrArg (graph (funcs (omega V) (pow (pow h)))) (funext fun s => by rw [hmv s])

theorem smallMakeRow_local {θ : V} (ot : Ord θ) :
    PredLocal θ (fun x y => x ∈ y) smallMakeRow := by
  intro h hh u v he
  exact smallMakeRow_agree fun k hk R => he k (ot.mem_trans hh hk) hk R

theorem smallRecord_eq {θ h : V} (ot : Ord θ) (hh : h ∈ θ) :
    app (smallRecord θ) h = smallMakeRow h (smallRecord θ) :=
  (mem_wfOn θ).rec_eq (by definable) smallMakeRow_df (smallMakeRow_local ot) hh

theorem op_mem_smallRecord {θ h R : V} (ot : Ord θ) :
    op h R ∈ smallRecord θ ↔ h ∈ θ ∧ R = smallMakeRow h (smallRecord θ) := by
  have dt : T₁ (recVal θ (fun x y => x ∈ y) smallMakeRow) :=
    defRecVal _ (by definable) smallMakeRow_df
  unfold smallRecord recGraph
  rw [op_mem_graph dt]
  refine and_congr_right fun hh => ?_
  rw [← app_recGraph (by definable) smallMakeRow_df hh]
  change R = app (smallRecord θ) h ↔ _
  rw [smallRecord_eq ot hh]
  rfl

theorem smallRecord_agree {α β : V} (oα : Ord α) (oβ : Ord β) :
    ∀ h, h ∈ α → h ∈ β → app (smallRecord α) h = app (smallRecord β) h := by
  refine oα.induction (fun h => h ∈ β → app (smallRecord α) h = app (smallRecord β) h)
    (by definable) ?_
  intro h hhα ih hhβ
  rw [smallRecord_eq oα hhα, smallRecord_eq oβ hhβ]
  refine smallMakeRow_agree fun k hk R => ?_
  have hkα := oα.mem_trans hhα hk
  have hkβ := oβ.mem_trans hhβ hk
  rw [op_mem_smallRecord oα, op_mem_smallRecord oβ]
  have h1 : app (smallRecord α) k = app (smallRecord β) k := ih k hk hkβ
  rw [smallRecord_eq oα hkα, smallRecord_eq oβ hkβ] at h1
  rw [h1]
  exact ⟨fun ⟨_, e⟩ => ⟨hkβ, e⟩, fun ⟨_, e⟩ => ⟨hkα, e⟩⟩

theorem smallMakeRow_isFun {h G : V} (oh : Ord h) :
    IsFun (smallMakeRow h G) (funcs (omega V) (pow (pow h))) (succ h) := by
  have df : T₁ (fun s => ifSet (smallRowMoves h G s ≠ ∅) (first (smallRowMoves h G s)) h) := by
    definable
  refine isFun_graph df fun s _ => ?_
  by_cases hne : smallRowMoves h G s ≠ ∅
  · rw [ifSet_pos hne]
    have hsub : smallRowMoves h G s ⊆ h := fun _ hx => (mem_smallRowMoves.mp hx).1
    exact mem_succ.mpr (.inl (hsub _ (first_mem oh hsub hne)))
  · rw [ifSet_neg hne]
    exact self_mem_succ h

theorem smallRecord_inBase {M γ : V} (hM : IsVModel M) (hγB : InBase M γ) (oγ : Ord γ) :
    InBase M (smallRecord γ) := by
  let Lγ := funcs (omega V) (pow (pow γ))
  let Rbound := pow (pow (pow (bin Lγ (succ γ))))
  have hRB : InBase M Rbound := ((InBase.omega hM).funcs hγB.pow.pow |>.bin hγB.succ).pow.pow.pow
  have hfun : IsFun (smallRecord γ) γ Rbound := by
    have dt : T₁ (recVal γ (fun x y => x ∈ y) smallMakeRow) :=
      defRecVal _ (by definable) smallMakeRow_df
    refine isFun_graph dt fun h hh => ?_
    rw [← app_recGraph (by definable) smallMakeRow_df hh]
    change app (smallRecord γ) h ∈ Rbound
    rw [smallRecord_eq oγ hh]
    have hf := smallMakeRow_isFun (G := smallRecord γ) (oγ.mem hh)
    refine mem_pow.mpr fun z hz => ?_
    obtain ⟨s, hs, rfl⟩ := hf.mem.mp hz
    have hsL : s ∈ Lγ := by
      have hsf := mem_funcs.mp hs
      refine mem_funcs.mpr ⟨hsf.1, fun n hn => ?_⟩
      refine mem_pow.mpr fun A hA => mem_pow.mpr fun w hw => ?_
      exact oγ.mem_subset hh w ((mem_pow.mp ((mem_pow.mp (hsf.app hn)) A hA)) w hw)
    have hy : app (smallMakeRow h (smallRecord γ)) s ∈ succ γ := by
      rcases mem_succ.mp (hf.app hs) with hlt | heq
      · exact mem_succ.mpr (.inl (oγ.mem_trans hh hlt))
      · exact mem_succ.mpr (.inl (heq.symm ▸ hh))
    exact op_mem_pow (mem_bin.mpr (.inl hsL)) (mem_bin.mpr (.inr hy))
  exact hγB.fun_inBase hRB hfun

theorem smallRecord_mem_vRank_succ {κ : V} (cκ : ClosedRank κ) :
    smallRecord κ ∈ vRank (succ κ) := by
  refine (mem_vRank_succ_iff cκ.ord).mpr fun z hz => ?_
  have dt : T₁ (recVal κ (fun x y => x ∈ y) smallMakeRow) :=
    defRecVal _ (by definable) smallMakeRow_df
  obtain ⟨h, hh, rfl⟩ := (mem_graph dt).mp hz
  rw [← app_recGraph (by definable) smallMakeRow_df hh]
  change op h (app (smallRecord κ) h) ∈ vRank κ
  rw [smallRecord_eq cκ.ord hh]
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hhB : InBase (vRank κ) h := ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord hh⟩
  have hRB : InBase (vRank κ) (smallMakeRow h (smallRecord κ)) :=
    ((InBase.omega hM).funcs hhB.pow.pow).fun_inBase hhB.succ (smallMakeRow_isFun (cκ.ord.mem hh))
  exact (hhB.op hRB).mem

/-! ## Section 2: Uniform `UP IsVModel` Predicates for `SmallRowGood` and `smallRecord` -/

def SmallTestsM (M k t : V) : Prop :=
  ThinM M k →
  (∀ D, D ∈ M → InKWM M k k D →
    MoveLawsM M t k D ∧
    (∃ tD, tD ∈ M ∧ op D tD ∈ t ∧ InKWM M k k tD) ∧
    (∀ kr, kr ∈ M → IsKRankM M k kr →
      ∀ rD, rD ∈ M → op D rD ∈ kr →
      ∀ tD, tD ∈ M → op D tD ∈ t →
      ∀ trD, trD ∈ M → op rD trD ∈ t → op tD trD ∈ kr)) ∧
  (∀ s, s ∈ M → ListAtM M k s →
    (∃ ω, ω ∈ M ∧ ω = omega V ∧ ∀ n, n ∈ ω → ∀ D, D ∈ M → op n D ∈ s → op D D ∈ t) →
    op s s ∈ t)

def SmallRespectsM (M G k t : V) : Prop :=
  ∀ s, s ∈ M → ListAtM M k s → op s s ∈ t →
    ∀ R, R ∈ M → op k R ∈ G → ∀ x, x ∈ M → op s x ∈ R → x ∈ k → op x x ∈ t

def SmallRowGoodM (M h G t : V) : Prop :=
  (∃ Vh, Vh ∈ M ∧ IsVRankM M h Vh ∧ IsFun t Vh Vh) ∧
  (∀ x, x ∈ h → ∀ tx, tx ∈ M → op x tx ∈ t → tx ∈ h ∧ (x = tx ∨ x ∈ tx)) ∧
  (ClosedRankM M h → ∀ k, k ∈ h → op k k ∈ t → SmallTestsM M k t ∧ SmallRespectsM M G k t)

def IsMoveM (M j G s x : V) : Prop :=
  ∃ t, t ∈ M ∧ (∃ Vj, Vj ∈ M ∧ IsVRankM M j Vj ∧ IsFun t Vj Vj) ∧
    SmallRowGoodM M j G t ∧ PassM M j s t ∧ ∃ tx, tx ∈ M ∧ op x tx ∈ t ∧ tx ≠ x

def IsSmallRecordM (M γ G : V) : Prop :=
  (∀ z, z ∈ G → ∃ j, j ∈ γ ∧ ∃ R, R ∈ M ∧ z = op j R) ∧
  (∀ j, j ∈ γ → ∃ R, R ∈ M ∧ op j R ∈ G ∧ ∀ R', R' ∈ M → op j R' ∈ G → R' = R) ∧
  (∀ j, j ∈ γ → ∀ R, R ∈ M → op j R ∈ G →
    (∃ ω, ω ∈ M ∧ ω = omega V ∧ ∃ p1, p1 ∈ M ∧ p1 = pow j ∧ ∃ p2, p2 ∈ M ∧ p2 = pow p1 ∧
      ∃ L, L ∈ M ∧ IsFuncsRel M ω p2 L ∧ ∃ sj, sj ∈ M ∧ sj = succ j ∧ IsFun R L sj) ∧
    (∀ s, s ∈ M → ListAtM M j s → ∀ y, y ∈ M → op s y ∈ R →
      ((y ∈ j ∧ IsMoveM M j G s y ∧ ∀ z, z ∈ j → IsMoveM M j G s z → y ⊆ z) ∨
       ((∀ z, z ∈ j → ¬ IsMoveM M j G s z) ∧ y = j))))

theorem UP.smallTestsM {Γ : Ctx V} {k t : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dt : UT IsVModel Γ t) :
    UP IsVModel Γ (fun M i => SmallTestsM M (k M i) (t M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have dA : UP IsVModel Γ (fun M i => ∀ D, D ∈ M → InKWM M (k M i) (k M i) D →
      MoveLawsM M (t M i) (k M i) D ∧
      (∃ tD, tD ∈ M ∧ op D tD ∈ t M i ∧ InKWM M (k M i) (k M i) tD) ∧
      (∀ kr, kr ∈ M → IsKRankM M (k M i) kr →
        ∀ rD, rD ∈ M → op D rD ∈ kr →
        ∀ tD, tD ∈ M → op D tD ∈ t M i →
        ∀ trD, trD ∈ M → op rD trD ∈ t M i → op tD trD ∈ kr)) :=
    .all (.imp (UP.inKWM dk.old dk.old .last)
      (.and (UP.moveLawsM dt.old dk.old .last)
        (.and (.ex (.and (UP.opMem hCT UT.last.old .last dt.old.old)
            (UP.inKWM dk.old.old dk.old.old .last)))
          (.all (.imp (UP.isKRankM dk.old.old .last)
            (.all (.imp (UP.opMem hCT UT.last.old.old .last UT.last.old)
              (.all (.imp (UP.opMem hCT UT.last.old.old.old .last dt.old.old.old.old)
                (.all (.imp (UP.opMem hCT UT.last.old.old .last dt.old.old.old.old.old)
                  (UP.opMem hCT UT.last.old .last UT.last.old.old.old))))))))))))
  have dB : UP IsVModel Γ (fun M i => ∀ s, s ∈ M → ListAtM M (k M i) s →
      (∃ ω, ω ∈ M ∧ ω = omega V ∧ ∀ n, n ∈ ω → ∀ D, D ∈ M → op n D ∈ s → op D D ∈ t M i) →
      op s s ∈ t M i) :=
    .all (.imp (UP.listAtM dk.old .last)
      (.imp (.ex (.and (UP.isOmega hCT .last)
          (UP.ball hCT .last (.all (.imp (UP.opMem hCT UT.last.old .last UT.last.old.old.old)
            (UP.opMem hCT .last .last dt.old.old.old.old))))))
        (UP.opMem hCT .last .last dt.old)))
  exact .imp (UP.thinM dk) (.and dA dB)

theorem UP.smallRespectsM {Γ : Ctx V} {G k t : V → Γ.I → V}
    (dG : UT IsVModel Γ G) (dk : UT IsVModel Γ k) (dt : UT IsVModel Γ t) :
    UP IsVModel Γ (fun M i => SmallRespectsM M (G M i) (k M i) (t M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .all (.imp (UP.listAtM dk.old .last)
    (.imp (UP.opMem hCT .last .last dt.old)
      (.all (.imp (UP.opMem hCT dk.old.old .last dG.old.old)
        (.all (.imp (UP.opMem hCT UT.last.old.old .last UT.last.old)
          (.imp (.mem .last dk.old.old.old) (UP.opMem hCT .last .last dt.old.old.old))))))))

theorem UP.smallRowGoodM {Γ : Ctx V} {h G t : V → Γ.I → V}
    (dh : UT IsVModel Γ h) (dG : UT IsVModel Γ G) (dt : UT IsVModel Γ t) :
    UP IsVModel Γ (fun M i => SmallRowGoodM M (h M i) (G M i) (t M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have d1 : UP IsVModel Γ (fun M i => ∃ Vh, Vh ∈ M ∧ IsVRankM M (h M i) Vh ∧ IsFun (t M i) Vh Vh) :=
    .ex (.and (UP.isVRankM dh.old .last) (UP.isFun hCT dt.old .last .last))
  have d2 : UP IsVModel Γ (fun M i => ∀ x, x ∈ h M i → ∀ tx, tx ∈ M → op x tx ∈ t M i →
      tx ∈ h M i ∧ (x = tx ∨ x ∈ tx)) :=
    UP.ball hCT dh (.all (.imp (UP.opMem hCT UT.last.old .last dt.old.old)
      (.and (.mem .last dh.old.old) (.or (.eq UT.last.old .last) (.mem UT.last.old .last)))))
  have d3 : UP IsVModel Γ (fun M i => ClosedRankM M (h M i) →
      ∀ k, k ∈ h M i → op k k ∈ t M i → SmallTestsM M k (t M i) ∧ SmallRespectsM M (G M i) k (t M i)) :=
    .imp (UP.closedRankM dh) (UP.ball hCT dh (.imp (UP.opMem hCT .last .last dt.old)
      (.and (UP.smallTestsM .last dt.old) (UP.smallRespectsM dG.old .last dt.old))))
  exact .and d1 (.and d2 d3)

theorem UP.isMoveM {Γ : Ctx V} {j G s x : V → Γ.I → V}
    (dj : UT IsVModel Γ j) (dG : UT IsVModel Γ G)
    (ds : UT IsVModel Γ s) (dx : UT IsVModel Γ x) :
    UP IsVModel Γ (fun M i => IsMoveM M (j M i) (G M i) (s M i) (x M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact .ex (.and (.ex (.and (UP.isVRankM dj.old.old .last) (UP.isFun hCT UT.last.old .last .last)))
    (.and (UP.smallRowGoodM dj.old dG.old .last)
      (.and (UP.passM dj.old ds.old .last)
        (.ex (.and (UP.opMem hCT dx.old.old .last UT.last.old) (.neg (.eq .last dx.old.old)))))))

theorem UP.isSmallRecordM {Γ : Ctx V} {γ G : V → Γ.I → V}
    (dγ : UT IsVModel Γ γ) (dG : UT IsVModel Γ G) :
    UP IsVModel Γ (fun M i => IsSmallRecordM M (γ M i) (G M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  have hCS : ∀ M : V, IsVModel M → ∀ x y : V, x ∈ M → y ⊆ x → y ∈ M := fun _ m _ _ => m.sub_closed
  have d1 : UP IsVModel Γ (fun M i => ∀ z, z ∈ G M i → ∃ j, j ∈ γ M i ∧ ∃ R, R ∈ M ∧ z = op j R) :=
    UP.ball hCT dG (UP.bex hCT dγ.old (.ex (UP.isOp hCT UT.last.old .last UT.last.old.old)))
  have d2 : UP IsVModel Γ (fun M i => ∀ j, j ∈ γ M i → ∃ R, R ∈ M ∧ op j R ∈ G M i ∧
      ∀ R', R' ∈ M → op j R' ∈ G M i → R' = R) :=
    UP.ball hCT dγ (.ex (.and (UP.opMem hCT UT.last.old .last dG.old.old)
      (.all (.imp (UP.opMem hCT UT.last.old.old .last dG.old.old.old) (.eq .last UT.last.old)))))
  have dRowFun : UP IsVModel Γ.more.more (fun M i =>
      ∃ ω, ω ∈ M ∧ ω = omega V ∧ ∃ p1, p1 ∈ M ∧ p1 = pow i.1.2 ∧ ∃ p2, p2 ∈ M ∧ p2 = pow p1 ∧
        ∃ L, L ∈ M ∧ IsFuncsRel M ω p2 L ∧ ∃ sj, sj ∈ M ∧ sj = succ i.1.2 ∧ IsFun i.2 L sj) :=
    .ex (.and (UP.isOmega hCT .last)
      (.ex (.and (UP.isPow hCT hCS UT.last.old.old.old .last)
        (.ex (.and (UP.isPow hCT hCS UT.last.old .last)
          (.ex (.and (UP.isFuncsRel hCT UT.last.old.old.old UT.last.old .last)
            (.ex (.and (UP.isSucc hCT UT.last.old.old.old.old.old.old .last)
              (UP.isFun hCT UT.last.old.old.old.old.old UT.last.old .last))))))))))
  have dRowVal : UP IsVModel Γ.more.more (fun M i =>
      ∀ s, s ∈ M → ListAtM M i.1.2 s → ∀ y, y ∈ M → op s y ∈ i.2 →
        ((y ∈ i.1.2 ∧ IsMoveM M i.1.2 (G M i.1.1) s y ∧
            ∀ z, z ∈ i.1.2 → IsMoveM M i.1.2 (G M i.1.1) s z → y ⊆ z) ∨
         ((∀ z, z ∈ i.1.2 → ¬ IsMoveM M i.1.2 (G M i.1.1) s z) ∧ y = i.1.2))) :=
    .all (.imp (UP.listAtM UT.last.old.old .last)
      (.all (.imp (UP.opMem hCT UT.last.old .last UT.last.old.old)
        (.or (.and (.mem .last UT.last.old.old.old)
            (.and (UP.isMoveM UT.last.old.old.old dG.old.old.old.old UT.last.old .last)
              (UP.ball hCT UT.last.old.old.old
                (.imp (UP.isMoveM UT.last.old.old.old.old dG.old.old.old.old.old UT.last.old.old .last)
                  (UT.sub hCT UT.last.old .last)))))
          (.and (UP.ball hCT UT.last.old.old.old
              (.neg (UP.isMoveM UT.last.old.old.old.old dG.old.old.old.old.old UT.last.old.old .last)))
            (.eq .last UT.last.old.old.old))))))
  have d3 : UP IsVModel Γ (fun M i => ∀ j, j ∈ γ M i → ∀ R, R ∈ M → op j R ∈ G M i →
      (∃ ω, ω ∈ M ∧ ω = omega V ∧ ∃ p1, p1 ∈ M ∧ p1 = pow j ∧ ∃ p2, p2 ∈ M ∧ p2 = pow p1 ∧
        ∃ L, L ∈ M ∧ IsFuncsRel M ω p2 L ∧ ∃ sj, sj ∈ M ∧ sj = succ j ∧ IsFun R L sj) ∧
      (∀ s, s ∈ M → ListAtM M j s → ∀ y, y ∈ M → op s y ∈ R →
        ((y ∈ j ∧ IsMoveM M j (G M i) s y ∧ ∀ z, z ∈ j → IsMoveM M j (G M i) s z → y ⊆ z) ∨
         ((∀ z, z ∈ j → ¬ IsMoveM M j (G M i) s z) ∧ y = j)))) :=
    UP.ball hCT dγ (.all (.imp (UP.opMem hCT UT.last.old .last dG.old.old) (.and dRowFun dRowVal)))
  exact .and d1 (.and d2 d3)

theorem smallTestsM_iff {M h k t : V} (hM : IsVModel M) (htM : t ∈ M)
    (ch : ClosedRank h) (hk : k ∈ h) (hkB : InBase M k)
    (ht : IsFun t (vRank h) (vRank h)) :
    SmallTestsM M k t ↔ SmallTests k t := by
  have ok : Ord k := ch.ord.mem hk
  have hcl := vRank_limit_closed ch.ord ch.omega_mem ch.limit
  have hkV : k ∈ vRank h := ord_mem_vRank ch.ord hk
  have hp2V : pow (pow k) ∈ vRank h := hcl.2.2.2.1 (hcl.2.2.2.1 hkV)
  have hListV : funcs (omega V) (pow (pow k)) ∈ vRank h :=
    vRank_limit_funcs ch.ord ch.omega_mem ch.limit (ord_mem_vRank ch.ord ch.omega_mem) hp2V
  have hop : ∀ u, u ∈ vRank h → op u (app t u) ∈ t ∧ app t u ∈ M := fun u hu => by
    have h1 := ht.op_mem.mpr ⟨hu, rfl⟩
    exact ⟨h1, hM.val_mem htM h1⟩
  have heq : ∀ u v, op u v ∈ t → v = app t u := fun u v huv => (ht.op_mem.mp huv).2
  unfold SmallTestsM SmallTests
  rw [thinM_iff hM hkB]
  refine imp_congr_right fun th => ?_
  have hKWB : InBase M (KW k k) := hkB.pow.pow.sub (KW_sub k k)
  have hkrM : kRank k k ∈ M := (hKWB.rank_of_wf (KRel_def k k) (th.kwf ok)).mem
  have hkrFun : IsFun (kRank k k) (KW k k) h :=
    (ch.rank_mem_vRank (hcl.2.2.2.2 hp2V (KW_sub k k)) (KRel_def k k) (th.kwf ok)).2
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun D hD => ?_, fun s hs hall => ?_⟩
    · have hDM : D ∈ M := hM.trans _ hKWB.mem D hD
      have hDV : D ∈ vRank h := trans_vRank ch.ord _ hp2V D (KW_sub k k D hD)
      obtain ⟨hmlM, ⟨tD, _, htDop, htDkw⟩, hkrP⟩ := hA D hDM ((inKWM_iff hM hkB hkB).mpr hD)
      have hml := (moveLawsM_iff hM htM ch hk hkB hD ht).mp hmlM
      have htDeq : tD = app t D := heq D tD htDop
      have htD_kw : app t D ∈ KW k k := htDeq ▸ (inKWM_iff hM hkB hkB).mp htDkw
      have hrDV : app (kRank k k) D ∈ vRank h := ord_mem_vRank ch.ord (hkrFun.app hD)
      have hkr_op : op D (app (kRank k k) D) ∈ kRank k k := hkrFun.op_mem.mpr ⟨hD, rfl⟩
      have hkr_res := hkrP (kRank k k) hkrM ((isKRankM_iff hM hkB ok th hkrM).mpr rfl)
        (app (kRank k k) D) (hM.val_mem hkrM hkr_op) hkr_op
        (app t D) (hop D hDV).2 (hop D hDV).1
        (app t (app (kRank k k) D)) (hop _ hrDV).2 (hop _ hrDV).1
      exact ⟨hml, htD_kw, (hkrFun.op_mem.mp hkr_res).2⟩
    · have hsM : s ∈ M := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
      have hsV : s ∈ vRank h := trans_vRank ch.ord _ hListV s (mem_funcs.mpr hs)
      have hopS := hB s hsM ((listAtM_iff hM hkB).mpr hs)
        ⟨omega V, (InBase.omega hM).mem, rfl, fun n hn D _ hD => by
          have hDeq : D = app s n := (hs.op_mem.mp hD).2
          rw [hDeq]
          have hDV : app s n ∈ vRank h := trans_vRank ch.ord _ hp2V _ (hs.app hn)
          exact ht.op_mem.mpr ⟨hDV, (hall n hn).symm⟩⟩
      exact (heq s s hopS).symm
  · rintro ⟨hA, hB⟩
    refine ⟨fun D _ hDM => ?_, fun s _ hsM ⟨_, _, rfl, hall⟩ => ?_⟩
    · have hD : D ∈ KW k k := (inKWM_iff hM hkB hkB).mp hDM
      have hDV : D ∈ vRank h := trans_vRank ch.ord _ hp2V D (KW_sub k k D hD)
      obtain ⟨hml, htDkw, hkrEq⟩ := hA D hD
      refine ⟨(moveLawsM_iff hM htM ch hk hkB hD ht).mpr hml,
        ⟨app t D, (hop D hDV).2, (hop D hDV).1, (inKWM_iff hM hkB hkB).mpr htDkw⟩, ?_⟩
      intro kr hkrIn hkrDef rD _ hrD tD _ htD trD _ htrD
      have hkr_eq : kr = kRank k k := (isKRankM_iff hM hkB ok th hkrIn).mp hkrDef
      subst hkr_eq
      have hrDeq : rD = app (kRank k k) D := (hkrFun.op_mem.mp hrD).2
      have htDeq : tD = app t D := heq D tD htD
      have htrDeq : trD = app t rD := heq rD trD htrD
      rw [htrDeq, hrDeq, htDeq, hkrEq]
      exact hkrFun.op_mem.mpr ⟨htDkw, rfl⟩
    · have hs : ListAt k s := (listAtM_iff hM hkB).mp hsM
      have hsV : s ∈ vRank h := trans_vRank ch.ord _ hListV s (mem_funcs.mpr hs)
      have hall' : ∀ n, n ∈ omega V → app t (app s n) = app s n := fun n hn => by
        have h1 : op n (app s n) ∈ s := hs.op_mem.mpr ⟨hn, rfl⟩
        have hsM' : s ∈ M := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
        exact (heq _ _ (hall n hn (app s n) (hM.val_mem hsM' h1) h1)).symm
      exact ht.op_mem.mpr ⟨hsV, (hB s hs hall').symm⟩

theorem smallRespectsM_iff {M h G k t : V} (hM : IsVModel M) (hGM : G ∈ M) (_htM : t ∈ M)
    (ch : ClosedRank h) (hk : k ∈ h) (hkB : InBase M k)
    (ht : IsFun t (vRank h) (vRank h)) :
    SmallRespectsM M G k t ↔ SmallRespects G k t := by
  have hcl := vRank_limit_closed ch.ord ch.omega_mem ch.limit
  have hkV : k ∈ vRank h := ord_mem_vRank ch.ord hk
  have hp2V : pow (pow k) ∈ vRank h := hcl.2.2.2.1 (hcl.2.2.2.1 hkV)
  have hListV : funcs (omega V) (pow (pow k)) ∈ vRank h :=
    vRank_limit_funcs ch.ord ch.omega_mem ch.limit (ord_mem_vRank ch.ord ch.omega_mem) hp2V
  have heq : ∀ u v, op u v ∈ t → v = app t u := fun u v huv => (ht.op_mem.mp huv).2
  constructor
  · intro hm s hs hts R hR x hx hxk
    have hsM : s ∈ M := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
    have hsV : s ∈ vRank h := trans_vRank ch.ord _ hListV s (mem_funcs.mpr hs)
    have hRM : R ∈ M := hM.val_mem hGM hR
    have hxM : x ∈ M := hM.trans _ hkB.mem x hxk
    have hopx := hm s hsM ((listAtM_iff hM hkB).mpr hs) (ht.op_mem.mpr ⟨hsV, hts.symm⟩) R hRM hR x hxM hx hxk
    exact (heq x x hopx).symm
  · intro hr s _ hsM hts R _ hR x _ hx hxk
    have hs : ListAt k s := (listAtM_iff hM hkB).mp hsM
    have hxV : x ∈ vRank h := ord_mem_vRank ch.ord (ch.ord.mem_trans hk hxk)
    exact ht.op_mem.mpr ⟨hxV, (hr s hs (heq s s hts).symm R hR x hx hxk).symm⟩

theorem smallRowGoodM_iff {M h G t : V} (hM : IsVModel M)
    (oh : Ord h) (hhM : h ∈ M) (hGM : G ∈ M) (htM : t ∈ M) :
    SmallRowGoodM M h G t ↔ SmallRowGood h G t := by
  have hvhM : vRank h ∈ M := by
    rcases hM with ⟨κ, cκ, rfl⟩ | ⟨κ, cκ, rfl⟩
    · exact vRank_mem_vRank cκ.ord (ord_of_mem_vRank cκ.ord oh hhM)
    · rcases mem_succ.mp (ord_of_mem_vRank cκ.ord.succ oh hhM) with hlt | rfl
      · exact vRank_mem_vRank cκ.ord.succ (mem_succ.mpr (.inl hlt))
      · exact (mem_vRank_succ_iff cκ.ord).mpr fun _ h => h
  have h1 : (∃ Vh, Vh ∈ M ∧ IsVRankM M h Vh ∧ IsFun t Vh Vh) ↔ IsFun t (vRank h) (vRank h) := by
    constructor
    · rintro ⟨Vh, hVhM, hVr, hf⟩
      rw [(isVRankM_iff hM oh hhM hVhM).mp hVr] at hf; exact hf
    · intro hf
      exact ⟨vRank h, hvhM, (isVRankM_iff hM oh hhM hvhM).mpr rfl, hf⟩
  unfold SmallRowGoodM SmallRowGood
  rw [h1]
  refine and_congr_right fun ht => ?_
  have heq : ∀ u v, op u v ∈ t → v = app t u := fun u v huv => (ht.op_mem.mp huv).2
  have h2 : (∀ x, x ∈ h → ∀ tx, tx ∈ M → op x tx ∈ t → tx ∈ h ∧ (x = tx ∨ x ∈ tx)) ↔
      (∀ x, x ∈ h → app t x ∈ h ∧ (x = app t x ∨ x ∈ app t x)) := by
    constructor
    · intro hm x hx
      have hop : op x (app t x) ∈ t := ht.op_mem.mpr ⟨ord_mem_vRank oh hx, rfl⟩
      exact hm x hx (app t x) (hM.val_mem htM hop) hop
    · intro hm x hx tx _ htx
      rw [heq x tx htx]; exact hm x hx
  rw [h2]
  refine and_congr_right fun _ => ?_
  rw [closedRankM_iff hM hhM]
  refine imp_congr_right fun ch => ?_
  constructor
  · intro hm k hk htk
    have hkB : InBase M k := InBase.of_mem hM hhM hk
    have hopk : op k k ∈ t := ht.op_mem.mpr ⟨ord_mem_vRank oh hk, htk.symm⟩
    have r := hm k hk hopk
    exact ⟨(smallTestsM_iff hM htM ch hk hkB ht).mp r.1,
           (smallRespectsM_iff hM hGM htM ch hk hkB ht).mp r.2⟩
  · intro hm k hk hopk
    have hkB : InBase M k := InBase.of_mem hM hhM hk
    have r := hm k hk (heq k k hopk).symm
    exact ⟨(smallTestsM_iff hM htM ch hk hkB ht).mpr r.1,
           (smallRespectsM_iff hM hGM htM ch hk hkB ht).mpr r.2⟩

theorem isMoveM_iff {M j G s x : V} (hM : IsVModel M)
    (hjB : InBase M j) (oj : Ord j) (hGM : G ∈ M) (hsM : s ∈ M) (hs : ListAt j s) (hx : x ∈ j) :
    IsMoveM M j G s x ↔ x ∈ smallRowMoves j G s := by
  have hvjB : InBase M (vRank j) := hjB.vRank_of_ord oj
  have hfjB : InBase M (funcs (vRank j) (vRank j)) := hvjB.funcs hvjB
  rw [mem_smallRowMoves]
  constructor
  · rintro ⟨t, htM, ⟨Vj, hVjM, hVr, htFun⟩, hgoodM, hpassM, tx, _, htx, hne⟩
    have hVjeq : Vj = vRank j := (isVRankM_iff hM oj hjB.mem hVjM).mp hVr
    subst hVjeq
    have hgood : SmallRowGood j G t := (smallRowGoodM_iff hM oj hjB.mem hGM htM).mp hgoodM
    have hpass : Pass j s t := (passM_iff hM hjB.mem hsM htM hs htFun (fun _ h => ord_mem_vRank oj h)).mp hpassM
    have htx_eq : tx = app t x := (htFun.op_mem.mp htx).2
    exact ⟨hx, t, mem_funcs.mpr htFun, hgood, hpass, htx_eq ▸ hne⟩
  · rintro ⟨_, t, htF, hgood, hpass, hne⟩
    have htFun : IsFun t (vRank j) (vRank j) := mem_funcs.mp htF
    have htM : t ∈ M := hM.trans _ hfjB.mem t htF
    have hop : op x (app t x) ∈ t := htFun.op_mem.mpr ⟨ord_mem_vRank oj hx, rfl⟩
    refine ⟨t, htM, ⟨vRank j, hvjB.mem, (isVRankM_iff hM oj hjB.mem hvjB.mem).mpr rfl, htFun⟩,
      (smallRowGoodM_iff hM oj hjB.mem hGM htM).mpr hgood,
      (passM_iff hM hjB.mem hsM htM hs htFun (fun _ h => ord_mem_vRank oj h)).mpr hpass,
      app t x, hM.val_mem htM hop, hop, hne⟩

theorem isSmallRecordM_iff {M γ G : V} (hM : IsVModel M)
    (oγ : Ord γ) (hγM : γ ∈ M) (hGM : G ∈ M) (hsrM : smallRecord γ ∈ M) :
    IsSmallRecordM M γ G ↔ G = smallRecord γ := by
  have hRecRow : ∀ j R, j ∈ γ → R ∈ M →
      (∀ k, k ∈ j → ∀ U, op k U ∈ G ↔ op k U ∈ smallRecord γ) →
      (((∃ ω, ω ∈ M ∧ ω = omega V ∧ ∃ p1, p1 ∈ M ∧ p1 = pow j ∧ ∃ p2, p2 ∈ M ∧ p2 = pow p1 ∧
        ∃ L, L ∈ M ∧ IsFuncsRel M ω p2 L ∧ ∃ sj, sj ∈ M ∧ sj = succ j ∧ IsFun R L sj) ∧
       (∀ s, s ∈ M → ListAtM M j s → ∀ y, y ∈ M → op s y ∈ R →
        ((y ∈ j ∧ IsMoveM M j G s y ∧ ∀ z, z ∈ j → IsMoveM M j G s z → y ⊆ z) ∨
         ((∀ z, z ∈ j → ¬ IsMoveM M j G s z) ∧ y = j)))) ↔
      R = smallMakeRow j (smallRecord γ)) := by
    intro j R hjγ hRM hagree
    have hjB : InBase M j := InBase.of_mem hM hγM hjγ
    have oj : Ord j := oγ.mem hjγ
    have hLB : InBase M (funcs (omega V) (pow (pow j))) := (InBase.omega hM).funcs hjB.pow.pow
    have hLsub : funcs (omega V) (pow (pow j)) ⊆ M := fun s hs => hM.trans _ hLB.mem s hs
    have hmv_eq : ∀ s, smallRowMoves j G s = smallRowMoves j (smallRecord γ) s := by
      intro s; apply ext; intro x; rw [mem_smallRowMoves, mem_smallRowMoves]
      exact and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ =>
        and_congr_left fun _ => ⟨SmallRowGood.agree hagree,
          SmallRowGood.agree fun k hk U => (hagree k hk U).symm⟩
    constructor
    · rintro ⟨⟨_, _, rfl, _, _, rfl, _, _, rfl, L, hLM, hLrel, _, _, rfl, hRfun⟩, hRval⟩
      have hLeq : L = funcs (omega V) (pow (pow j)) := (isFuncsRel_iff hM.trans hLM hLsub).mp hLrel
      subst hLeq
      apply IsFun.ext hRfun (smallMakeRow_isFun oj)
      intro s hs
      have hsM : s ∈ M := hLsub s hs
      have hsL : ListAt j s := mem_funcs.mp hs
      have hop : op s (app R s) ∈ R := hRfun.op_mem.mpr ⟨hs, rfl⟩
      have hval := hRval s hsM ((listAtM_iff hM hjB).mpr hsL) (app R s) (hM.val_mem hRM hop) hop
      have hsr_app : app (smallMakeRow j (smallRecord γ)) s =
          ifSet (smallRowMoves j (smallRecord γ) s ≠ ∅) (first (smallRowMoves j (smallRecord γ) s)) j := by
        have df : T₁ (fun u => ifSet (smallRowMoves j (smallRecord γ) u ≠ ∅)
            (first (smallRowMoves j (smallRecord γ) u)) j) := by definable
        exact app_graph df hs
      rw [hsr_app]
      rcases hval with ⟨hyj, hymv, hymin⟩ | ⟨hnone, hyj⟩
      · have hyin : app R s ∈ smallRowMoves j (smallRecord γ) s := by
          rw [← hmv_eq s]; exact (isMoveM_iff hM hjB oj hGM hsM hsL hyj).mp hymv
        have hne : smallRowMoves j (smallRecord γ) s ≠ ∅ := neEmpty_of_mem hyin
        rw [ifSet_pos hne]
        have hmin' : ∀ z, z ∈ smallRowMoves j (smallRecord γ) s → app R s ⊆ z := fun z hz => by
          rw [← hmv_eq s] at hz
          have hzj : z ∈ j := (mem_smallRowMoves.mp hz).1
          exact hymin z hzj ((isMoveM_iff hM hjB oj hGM hsM hsL hzj).mpr hz)
        exact (desc_eq (p := fun w => w ∈ smallRowMoves j (smallRecord γ) s ∧
            ∀ z, z ∈ smallRowMoves j (smallRecord γ) s → w ⊆ z) ⟨hyin, hmin'⟩
          fun w hw => ext fun u => ⟨hw.2 _ hyin u, hmin' w hw.1 u⟩).symm
      · have hemp : smallRowMoves j (smallRecord γ) s = ∅ := by
          apply ext; intro z
          exact ⟨fun hz => by
            rw [← hmv_eq s] at hz
            have hzj : z ∈ j := (mem_smallRowMoves.mp hz).1
            exact (hnone z hzj ((isMoveM_iff hM hjB oj hGM hsM hsL hzj).mpr hz)).elim,
            fun hz => (not_mem_empty z hz).elim⟩
        rw [ifSet_neg (fun h => h hemp), hyj]
    · rintro rfl
      have hRfun := smallMakeRow_isFun (G := smallRecord γ) oj
      refine ⟨⟨omega V, (InBase.omega hM).mem, rfl, pow j, hjB.pow.mem, rfl,
        pow (pow j), hjB.pow.pow.mem, rfl, funcs (omega V) (pow (pow j)), hLB.mem,
        (isFuncsRel_iff hM.trans hLB.mem hLsub).mpr rfl, succ j, hjB.succ.mem, rfl, hRfun⟩, ?_⟩
      intro s hsM hsLM y _ hsy
      have hsL : ListAt j s := (listAtM_iff hM hjB).mp hsLM
      have hs : s ∈ funcs (omega V) (pow (pow j)) := mem_funcs.mpr hsL
      have hyeq : y = app (smallMakeRow j (smallRecord γ)) s := (hRfun.op_mem.mp hsy).2
      have hsr_app : app (smallMakeRow j (smallRecord γ)) s =
          ifSet (smallRowMoves j (smallRecord γ) s ≠ ∅) (first (smallRowMoves j (smallRecord γ) s)) j := by
        have df : T₁ (fun u => ifSet (smallRowMoves j (smallRecord γ) u ≠ ∅)
            (first (smallRowMoves j (smallRecord γ) u)) j) := by definable
        exact app_graph df hs
      rw [hyeq, hsr_app]
      by_cases hne : smallRowMoves j (smallRecord γ) s ≠ ∅
      · rw [ifSet_pos hne]
        have hsub : smallRowMoves j (smallRecord γ) s ⊆ j := fun _ h => (mem_smallRowMoves.mp h).1
        obtain ⟨z0, hz0, hzmin⟩ := oj.minimal hsub hne
        have hf_eq : first (smallRowMoves j (smallRecord γ) s) = z0 :=
          desc_eq ⟨hz0, hzmin⟩ fun w hw => ext fun u => ⟨hw.2 z0 hz0 u, hzmin w hw.1 u⟩
        rw [hf_eq]
        have hz0j : z0 ∈ j := hsub z0 hz0
        left
        refine ⟨hz0j, (isMoveM_iff hM hjB oj hGM hsM hsL hz0j).mpr (hmv_eq s ▸ hz0), fun z hzj hzmv => ?_⟩
        exact hzmin z (hmv_eq s ▸ (isMoveM_iff hM hjB oj hGM hsM hsL hzj).mp hzmv)
      · rw [ifSet_neg hne]
        right
        refine ⟨fun z hzj hzmv => hne (neEmpty_of_mem (hmv_eq s ▸ (isMoveM_iff hM hjB oj hGM hsM hsL hzj).mp hzmv)), rfl⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hind : ∀ j, j ∈ γ → ∀ R, op j R ∈ G ↔ op j R ∈ smallRecord γ := by
      refine oγ.induction (fun j => ∀ R, op j R ∈ G ↔ op j R ∈ smallRecord γ) (by definable) ?_
      intro j hjγ ih R
      rw [op_mem_smallRecord oγ]
      constructor
      · intro hjR
        have hRM : R ∈ M := hM.val_mem hGM hjR
        exact ⟨hjγ, (hRecRow j R hjγ hRM ih).mp (h3 j hjγ R hRM hjR)⟩
      · rintro ⟨_, rfl⟩
        obtain ⟨R0, hR0M, hjR0, _⟩ := h2 j hjγ
        have hR0eq : R0 = smallMakeRow j (smallRecord γ) := (hRecRow j R0 hjγ hR0M ih).mp (h3 j hjγ R0 hR0M hjR0)
        exact hR0eq ▸ hjR0
    apply ext; intro z
    constructor
    · intro hzG
      obtain ⟨j, hjγ, R, _, rfl⟩ := h1 z hzG
      exact (hind j hjγ R).mp hzG
    · intro hzS
      have dt : T₁ (recVal γ (fun x y => x ∈ y) smallMakeRow) :=
        defRecVal _ (by definable) smallMakeRow_df
      obtain ⟨j, hjγ, rfl⟩ := (mem_graph dt).mp hzS
      exact (hind j hjγ _).mpr hzS
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have dt : T₁ (recVal γ (fun x y => x ∈ y) smallMakeRow) :=
        defRecVal _ (by definable) smallMakeRow_df
      obtain ⟨j, hjγ, rfl⟩ := (mem_graph dt).mp hz
      exact ⟨j, hjγ, _, hM.val_mem hsrM hz, rfl⟩
    · intro j hjγ
      have hop : op j (smallMakeRow j (smallRecord γ)) ∈ smallRecord γ :=
        (op_mem_smallRecord oγ).mpr ⟨hjγ, rfl⟩
      exact ⟨_, hM.val_mem hsrM hop, hop, fun R' _ hR' => ((op_mem_smallRecord oγ).mp hR').2⟩
    · intro j hjγ R hRM hjR
      have hReq : R = smallMakeRow j (smallRecord γ) := ((op_mem_smallRecord oγ).mp hjR).2
      exact (hRecRow j R hjγ hRM (fun _ _ _ => Iff.rfl)).mpr hReq

/-! ## Section 3: Every `Elementary (vRank κ) q` Satisfies `SmallRowGood κ (smallRecord κ) q` -/

private theorem ElemEmb.isV_empty {M N e : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (h0 : (∅ : V) ∈ M) : app e ∅ = ∅ :=
  (UP.emb1 (p := fun _ z => z = ∅) (UP.isEmpty isVModel_trans .last) hM hN ee h0).mp rfl

private theorem ElemEmb.isV_succ {M N e x : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hsx : succ x ∈ M) : app e (succ x) = succ (app e x) :=
  (UP.emb2 (p := fun _ a b => b = succ a) (UP.isSucc isVModel_trans UT.last.old .last) hM hN ee hx hsx).mp rfl

private theorem ElemEmb.isV_omega {M N e : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hω : omega V ∈ M) : app e (omega V) = omega V :=
  (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega isVModel_trans .last) hM hN ee hω).mp rfl

private theorem ElemEmb.isV_cap {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app e (cap x y) = cap (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = cap a b)
    (UP.isCap isVModel_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hc).mp rfl

private theorem ElemEmb.isV_diff {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hd : diff x y ∈ M) :
    app e (diff x y) = diff (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = diff a b)
    (UP.isDiff isVModel_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hd).mp rfl

private theorem ElemEmb.isV_pow {M N e x : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hp : pow x ∈ M) :
    app e (pow x) = pow (app e x) :=
  (UP.emb2 (p := fun _ a b => b = pow a)
    (UP.isPow isVModel_trans isVModel_sub UT.last.old .last) hM hN ee hx hp).mp rfl

private theorem ElemEmb.isV_fun {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVModel_trans UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

private theorem ElemEmb.isV_opMem {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVModel_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

theorem Elementary.vRank_props {κ q : V} (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    (∀ α, α ∈ κ → app q α ∈ κ ∧ (α = app q α ∨ α ∈ app q α)) ∧
    (∀ n, n ∈ omega V → app q n = n) ∧
    (app q (omega V) = omega V) := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have hord : ∀ α, α ∈ κ → app q α ∈ κ := fun α hα => by
    have hαM : α ∈ vRank κ := ord_mem_vRank cκ.ord hα
    exact ord_of_mem_vRank cκ.ord ((ee.ord_iff hM.trans hM.trans hαM).mp (cκ.ord.mem hα)) (ee.1.app hαM)
  have hmono : ∀ α, α ∈ κ → α ⊆ app q α :=
    cκ.ord.induction (fun α => α ⊆ app q α) (by definable) fun α hα ih β hβ => by
      have hβκ := cκ.ord.mem_trans hα hβ
      have h1 := (ee.preserves (ord_mem_vRank cκ.ord hβκ) (ord_mem_vRank cκ.ord hα)).mp hβ
      exact (cκ.ord.mem (hord α hα)).subset_mem (cκ.ord.mem hβκ) h1 (ih β hβ)
  have hinc : ∀ α, α ∈ κ → app q α ∈ κ ∧ (α = app q α ∨ α ∈ app q α) := fun α hα =>
    ⟨hord α hα, ((cκ.ord.mem hα).subset_iff (cκ.ord.mem (hord α hα))).mp (hmono α hα) |>.symm⟩
  have h0 : app q ∅ = ∅ := ee.isV_empty hM hM (InBase.empty hM).mem
  have hsucc : ∀ x, x ∈ vRank κ → app q (succ x) = succ (app q x) := fun x hxM =>
    ee.isV_succ hM hM hxM (IsClosedV.inBase ⟨κ, cκ, rfl⟩ hxM).succ.mem
  have hω_fix : ∀ n, n ∈ omega V → app q n = n :=
    omega_induction (fun n => app q n = n) (by definable) h0 fun n hn ih => by
      rw [hsucc n (ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem hn)), ih]
  have hω : app q (omega V) = omega V := ee.isV_omega hM hM (InBase.omega hM).mem
  exact ⟨hinc, hω_fix, hω⟩

theorem Elementary.smallRowGood {κ q : V} (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    SmallRowGood κ (smallRecord κ) q := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  obtain ⟨hinc, hω_fix, hω⟩ := eq.vRank_props cκ
  have hB : ∀ x, x ∈ vRank κ → InBase (vRank κ) x := fun x hx => ⟨κ, cκ, .inl rfl, hx⟩
  have hcap : ∀ x y, x ∈ vRank κ → y ∈ vRank κ → app q (cap x y) = cap (app q x) (app q y) :=
    fun x y hx hy => ee.isV_cap hM hM hx hy (hB x hx).cap.mem
  have hdiff : ∀ x y, x ∈ vRank κ → y ∈ vRank κ → app q (diff x y) = diff (app q x) (app q y) :=
    fun x y hx hy => ee.isV_diff hM hM hx hy (hB x hx).diff.mem
  have hpow : ∀ x, x ∈ vRank κ → app q (pow x) = pow (app q x) := fun x hx =>
    ee.isV_pow hM hM hx (hB x hx).pow.mem
  have hfun : ∀ f a b, f ∈ vRank κ → a ∈ vRank κ → b ∈ vRank κ →
      (IsFun f a b ↔ IsFun (app q f) (app q a) (app q b)) := fun f a b hf ha hb =>
    ee.isV_fun hM hM hf ha hb
  have hopM : ∀ f x y, f ∈ vRank κ → x ∈ vRank κ → y ∈ vRank κ →
      (op x y ∈ f ↔ op (app q x) (app q y) ∈ app q f) := fun f x y hf hx hy =>
    ee.isV_opMem hM hM hf hx hy
  have happ : ∀ f a b x, a ∈ vRank κ → b ∈ vRank κ → IsFun f a b → x ∈ a →
      app q (app f x) = app (app q f) (app q x) := fun f a b x ha hb hf hx => by
    have hfM : f ∈ vRank κ := ((hB a ha).fun_inBase (hB b hb) hf).mem
    have hxM : x ∈ vRank κ := hM.trans a ha x hx
    have hfxM : app f x ∈ vRank κ := hM.trans b hb _ (hf.app hx)
    have hqf : IsFun (app q f) (app q a) (app q b) := (hfun f a b hfM ha hb).mp hf
    have hop1 : op (app q x) (app q (app f x)) ∈ app q f :=
      (hopM f x (app f x) hfM hxM hfxM).mp (hf.op_mem.mpr ⟨hx, rfl⟩)
    exact (hqf.op_mem.mp hop1).2
  have hless : ∀ a b f g, a ∈ vRank κ → b ∈ vRank κ → IsFun f a b → IsFun g a b →
      app q (less a f g) = less (app q a) (app q f) (app q g) := fun a b f g ha hb hf hg => by
    have hfM : f ∈ vRank κ := ((hB a ha).fun_inBase (hB b hb) hf).mem
    have hgM : g ∈ vRank κ := ((hB a ha).fun_inBase (hB b hb) hg).mem
    have hLM : less a f g ∈ vRank κ := hM.sub_closed ha (fun _ h => (mem_less.mp h).1)
    have hqf : IsFun (app q f) (app q a) (app q b) := (hfun f a b hfM ha hb).mp hf
    have hqg : IsFun (app q g) (app q a) (app q b) := (hfun g a b hgM ha hb).mp hg
    have dL : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M i => IsLessRel M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.isLessRel isVModel_trans UT.last.old.old.old UT.last.old.old UT.last.old .last
    apply ext; intro y; rw [mem_less]
    have hqL_sub : app q (less a f g) ⊆ app q a :=
      (ee.sub_iff hM.trans hM.trans hLM ha).mp (fun _ h => (mem_less.mp h).1)
    by_cases hy : y ∈ app q a
    · have hsat : IsLessRel (vRank κ) (app q a) (app q f) (app q g) (app q (less a f g)) := by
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
        have hiM : InM (vRank κ) (Γ := (Ctx.nil V).more.more.more.more) (((((), a), f), g), less a f g) :=
          ((((InM.nil _ ()).more ha).more hfM).more hgM).more hLM
        have hiN : InM (vRank κ) (Γ := (Ctx.nil V).more.more.more.more)
            (((((), app q a), app q f), app q g), app q (less a f g)) :=
          ((((InM.nil _ ()).more (ee.1.app ha)).more (ee.1.app hfM)).more (ee.1.app hgM)).more (ee.1.app hLM)
        have hvM : ∀ k, v4 (((((), a), f), g), less a f g) k ∈ vRank κ := fun k => match k with
          | ⟨0, _⟩ => ha | ⟨1, _⟩ => hfM | ⟨2, _⟩ => hgM | ⟨3, _⟩ => hLM
        have h1 := (ee.2 φ _ hvM).mp ((hφ _ hM _ hiM).mpr
          ((isLessRel_iff hM.trans ha hfM hgM hLM hf hg).mpr rfl))
        have hf4 : (fun k => app q (v4 (((((), a), f), g), less a f g) k)) =
            v4 (((((), app q a), app q f), app q g), app q (less a f g)) := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
        rw [hf4] at h1
        exact (hφ _ hM _ hiN).mp h1
      have heq := (isLessRel_iff hM.trans (ee.1.app ha) (ee.1.app hfM) (ee.1.app hgM) (ee.1.app hLM) hqf hqg).mp hsat
      rw [heq, mem_less]
    · exact ⟨fun h => (hy (hqL_sub y h)).elim, fun ⟨h, _⟩ => (hy h).elim⟩
  refine ⟨eq.1, hinc, fun _ k hk hqk => ?_⟩
  have ok : Ord k := cκ.ord.mem hk
  have hkM : k ∈ vRank κ := ord_mem_vRank cκ.ord hk
  have hkB : InBase (vRank κ) k := hB k hkM
  constructor
  · -- SmallTests k q
    intro th
    have hkrM : kRank k k ∈ vRank κ := (hkB.pow.pow.sub (KW_sub k k) |>.rank_of_wf (KRel_def k k) (th.kwf ok)).mem
    have hkrFix : app q (kRank k k) = kRank k k := by
      have h1 := (UP.emb2 (UP.isKRankM UT.last.old .last) hM hM ee hkM hkrM).mp
        ((isKRankM_iff hM hkB ok th hkrM).mpr rfl)
      rw [hqk] at h1
      exact (isKRankM_iff hM hkB ok th (ee.1.app hkrM)).mp h1
    have hkrFun : IsFun (kRank k k) (KW k k) κ :=
      (cκ.rank_mem_vRank (hkB.pow.pow.sub (KW_sub k k)).mem (KRel_def k k) (th.kwf ok)).2
    have hKWM : KW k k ∈ vRank κ := (hkB.pow.pow.sub (KW_sub k k)).mem
    constructor
    · intro D hD
      have hDM : D ∈ vRank κ := hM.trans _ hKWM D hD
      have hqD_kw : app q D ∈ KW k k := by
        have h1 := (UP.emb2 (p := fun M a D => InKWM M a a D) (UP.inKWM UT.last.old UT.last.old .last) hM hM ee hkM hDM).mp
          ((inKWM_iff hM hkB hkB).mpr hD)
        rw [hqk] at h1
        exact (inKWM_iff hM hkB hkB).mp h1
      have hml : MoveLaws q k D := by
        refine ⟨hqk, fun x hx => (hinc x (cκ.ord.mem_trans hk hx)).2, ?_, ?_, ?_, ?_, ?_⟩
        · intro A hA x hx
          exact ee.preserves (ord_mem_vRank cκ.ord (cκ.ord.mem_trans hk hx)) (hM.sub_closed hkM hA)
        · intro A hA
          have h1 := (ee.sub_iff hM.trans hM.trans (hM.sub_closed hkM hA) hkM).mp hA
          rwa [hqk] at h1
        · intro x hx
          have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans hk hx)
          refine ⟨hqk.symm ▸ ok,
            fun A B hA hB => hcap A B (hM.sub_closed hxM hA) (hM.sub_closed hxM hB),
            fun A hA => hdiff x A hxM (hM.sub_closed hxM hA),
            fun f hf => (hfun f x k ((hB x hxM).fun_inBase hkB hf).mem hxM hkM).mp hf,
            fun f g hf hg => hless x k f g hxM hkM hf hg⟩
        · intro A hA x hx
          exact hcap A x (hM.sub_closed hkM hA) (ord_mem_vRank cκ.ord (cκ.ord.mem_trans hk hx))
        · intro A hA
          exact ee.preserves (hM.sub_closed hkM hA) hDM
      have hkr_comm : app q (app (kRank k k) D) = app (kRank k k) (app q D) := by
        have hrDM : app (kRank k k) D ∈ vRank κ := ord_mem_vRank cκ.ord (hkrFun.app hD)
        have hop1 : op (app q D) (app q (app (kRank k k) D)) ∈ app q (kRank k k) :=
          (hopM (kRank k k) D (app (kRank k k) D) hkrM hDM hrDM).mp (hkrFun.op_mem.mpr ⟨hD, rfl⟩)
        rw [hkrFix] at hop1
        exact (hkrFun.op_mem.mp hop1).2
      exact ⟨hml, hqD_kw, hkr_comm⟩
    · intro s hs hall
      have hp2M : pow (pow k) ∈ vRank κ := hkB.pow.pow.mem
      have hsM : s ∈ vRank κ := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
      have hqp2 : app q (pow (pow k)) = pow (pow k) := by rw [hpow _ hkB.pow.mem, hpow _ hkM, hqk]
      have hqs : IsFun (app q s) (omega V) (pow (pow k)) := by
        have h1 := (hfun s (omega V) (pow (pow k)) hsM (InBase.omega hM).mem hp2M).mp hs
        rwa [hω, hqp2] at h1
      apply IsFun.ext hqs hs
      intro n hn
      have h1 := happ s (omega V) (pow (pow k)) n (InBase.omega hM).mem hp2M hs hn
      rw [hω_fix n hn, hall n hn] at h1
      exact h1.symm
  · -- SmallRespects (smallRecord κ) k q
    have hsk : succ k ∈ κ := cκ.limit k hk
    have hskM : succ k ∈ vRank κ := ord_mem_vRank cκ.ord hsk
    have hsrM : smallRecord (succ k) ∈ vRank κ := (smallRecord_inBase hM (hB _ hskM) ok.succ).mem
    have hqsk : app q (succ k) = succ k := by
      have h1 := ee.isV_succ hM hM hkM hskM
      rwa [hqk] at h1
    have hsrFix : app q (smallRecord (succ k)) = smallRecord (succ k) := by
      have h1 := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hM hM ee hskM hsrM).mp
        ((isSmallRecordM_iff hM ok.succ hskM hsrM hsrM).mpr rfl)
      rw [hqsk] at h1
      exact (isSmallRecordM_iff hM ok.succ hskM (ee.1.app hsrM) hsrM).mp h1
    intro s hs hqs R hR x hx hxk
    have hReq : R = app (smallRecord κ) k := by
      have h1 := ((op_mem_smallRecord cκ.ord).mp hR).2
      rw [smallRecord_eq cκ.ord hk]; exact h1
    have hRsk : op k R ∈ smallRecord (succ k) := by
      rw [op_mem_smallRecord ok.succ]
      refine ⟨self_mem_succ k, ?_⟩
      have hagr := smallRecord_agree cκ.ord ok.succ k hk (self_mem_succ k)
      rw [smallRecord_eq ok.succ (self_mem_succ k)] at hagr
      rw [hReq, hagr]
    have hRM : R ∈ vRank κ := hM.val_mem hsrM hRsk
    have hqR : app q R = R := by
      have h1 := (hopM (smallRecord (succ k)) k R hsrM hkM hRM).mp hRsk
      rw [hqk, hsrFix] at h1
      have h2 := ((op_mem_smallRecord ok.succ).mp h1).2
      have h3 := ((op_mem_smallRecord ok.succ).mp hRsk).2
      exact h2.trans h3.symm
    have hRfun : IsFun R (funcs (omega V) (pow (pow k))) (succ k) := by
      have h3 := ((op_mem_smallRecord ok.succ).mp hRsk).2
      rw [h3]; exact smallMakeRow_isFun ok
    have hsM : s ∈ vRank κ := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
    have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans hk hxk)
    have hopx := (hopM R s x hRM hsM hxM).mp hx
    rw [hqs, hqR] at hopx
    have h1 := (hRfun.op_mem.mp hx).2
    have h2 := (hRfun.op_mem.mp hopx).2
    exact h2.trans h1.symm

/-! ## Section 4: `TR2Minus`, `P2Fixing`, `codeSubset` Coding, and Diagonal Lemma -/

/-- Lifting `q : V_κ ≺ V_κ` to `q^+(A) = ⋃_{ξ < κ} q(A ∩ ξ)` for `A ⊆ κ`. -/
def liftFun (κ q A : V) : V :=
  un (repl κ (fun ξ => app q (cap A ξ)))

/-- Second-order `TR2Minus κ`: every `S ⊆ P(κ)` is preserved by `q^+` for some `q : V_κ ≺ V_κ`. -/
def TR2Minus (κ : V) : Prop :=
  ∀ S, S ⊆ pow κ → ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
    ∀ A, A ∈ pow κ → (A ∈ S ↔ liftFun κ q A ∈ S)

/-- `P2Fixing κ`: every `S ⊆ P(κ)` is fixed by some `q : V_{κ+2} ≺ V_{κ+2}` with `crit(q) < κ` and `q(κ) = κ`. -/
def P2Fixing (κ : V) : Prop :=
  ∀ S, S ⊆ pow κ → ∃ q c, Elementary (vRank (succ (succ κ))) q ∧ CriticalAt q c ∧ c ∈ κ ∧
    app q κ = κ ∧ app q S = S

theorem mem_liftFun {κ q A x : V} :
    x ∈ liftFun κ q A ↔ ∃ ξ, ξ ∈ κ ∧ x ∈ app q (cap A ξ) := by
  unfold liftFun
  rw [mem_un]
  constructor
  · rintro ⟨w, hw, hxw⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hw
    exact ⟨ξ, hξ, hxw⟩
  · rintro ⟨ξ, hξ, hxw⟩
    exact ⟨app q (cap A ξ), (mem_repl (by definable)).mpr ⟨ξ, hξ, rfl⟩, hxw⟩

theorem liftFun_sub {κ q A : V} (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) (_hA : A ⊆ κ) :
    liftFun κ q A ⊆ κ := by
  intro x hx
  obtain ⟨ξ, hξ, hxξ⟩ := mem_liftFun.mp hx
  have hξM : ξ ∈ vRank κ := ord_mem_vRank cκ.ord hξ
  have hsub : cap A ξ ⊆ ξ := fun _ h => (mem_cap.mp h).2
  have hqsub := (eq.toElemEmb.sub_iff (trans_vRank cκ.ord) (trans_vRank cκ.ord)
    ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hξM hsub) hξM).mp hsub
  have hqξ : app q ξ ∈ κ := (eq.vRank_props cκ).1 ξ hξ |>.1
  exact cκ.ord.mem_trans hqξ (hqsub x hxξ)

/-- `P2Fixing κ` implies `TR2Minus κ` for every `ClosedRank κ`. -/
theorem P2Fixing.to_TR2Minus {κ : V} (cκ : ClosedRank κ) (hp2 : P2Fixing κ) : TR2Minus κ := by
  intro S hS
  obtain ⟨q, c, eq, cqc, hcκ, hqκ, hqS⟩ := hp2 S hS
  have hM2 := trans_vRank cκ.ord.succ.succ
  have ee := eq.toElemEmb
  have hv1M : vRank (succ κ) ∈ vRank (succ (succ κ)) := (mem_vRank_succ_iff cκ.ord.succ).mpr fun _ h => h
  have hv0M : vRank κ ∈ vRank (succ (succ κ)) :=
    vRank_mono_mem cκ.ord.succ.succ (self_mem_succ (succ κ)) _ ((mem_vRank_succ_iff cκ.ord).mpr fun _ h => h)
  have hv0_in_v1 : vRank κ ∈ vRank (succ κ) := (mem_vRank_succ_iff cκ.ord).mpr fun _ h => h
  have hqv1 : app q (vRank (succ κ)) = vRank (succ κ) := by
    let maxF : Formula Unit := Formula.all (subSatF none (some ()))
    have hsat : maxF.sat (vRank (succ (succ κ))) (fun _ => vRank (succ κ)) := fun z hz =>
      (subSatF_spec hM2 (x := none) (y := some ()) (v := extendEnv (fun _ => vRank (succ κ)) z) hz).mpr
        ((mem_vRank_succ_iff cκ.ord.succ).mp hz)
    have hqsat := (ee.2 maxF (fun _ => vRank (succ κ)) (fun _ => hv1M)).mp hsat
    have h1 : app q (vRank (succ κ)) ⊆ vRank (succ κ) := (mem_vRank_succ_iff cκ.ord.succ).mp (ee.1.app hv1M)
    have h2 : vRank (succ κ) ⊆ app q (vRank (succ κ)) :=
      (subSatF_spec hM2 (x := none) (y := some ()) (v := extendEnv (fun _ => app q (vRank (succ κ))) (vRank (succ κ))) hv1M).mp
        (hqsat (vRank (succ κ)) hv1M)
    exact ext fun z => ⟨h1 z, h2 z⟩
  have hqv0 : app q (vRank κ) = vRank κ := by
    let maxInF : Formula Bool :=
      (Formula.mem true false).and
        (Formula.all ((Formula.mem none (some false)).imp (subSatF none (some true))))
    have hsat : maxInF.sat (vRank (succ (succ κ))) (env2 (vRank κ) (vRank (succ κ))) := by
      simp only [maxInF, Formula.sat, Formula.sat_imp]
      refine ⟨hv0_in_v1, fun z hz hzv1 => ?_⟩
      exact (subSatF_spec hM2 (x := none) (y := some true)
        (v := extendEnv (env2 (vRank κ) (vRank (succ κ))) z) hz).mpr
        ((mem_vRank_succ_iff cκ.ord).mp hzv1)
    have hqsat := (ee.2 maxInF (env2 (vRank κ) (vRank (succ κ))) (env2_in hv0M hv1M)).mp hsat
    have hfun : (fun b => app q (env2 (vRank κ) (vRank (succ κ)) b)) =
        env2 (app q (vRank κ)) (vRank (succ κ)) := by
      funext b; cases b with | true => rfl | false => exact hqv1
    rw [hfun] at hqsat
    simp only [maxInF, Formula.sat, Formula.sat_imp] at hqsat
    have h1 : app q (vRank κ) ⊆ vRank κ := (mem_vRank_succ_iff cκ.ord).mp hqsat.1
    have h2 : vRank κ ⊆ app q (vRank κ) :=
      (subSatF_spec hM2 (x := none) (y := some true)
        (v := extendEnv (env2 (app q (vRank κ)) (vRank (succ κ))) (vRank κ)) hv0M).mp
        (hqsat.2 (vRank κ) hv0M hv0_in_v1)
    exact ext fun z => ⟨h1 z, h2 z⟩
  have hrel : ∀ {ι : Type} (φ : Formula ι), ∃ ψ : Formula (Option ι),
      ∀ (v : ι → V), (∀ i, v i ∈ vRank κ) →
        (φ.sat (vRank κ) v ↔ ψ.sat (vRank (succ (succ κ))) (extendEnv v (vRank κ))) := by
    intro ι φ
    induction φ with
    | mem a b => exact ⟨.mem (some a) (some b), fun _ _ => Iff.rfl⟩
    | eq a b => exact ⟨.eq (some a) (some b), fun _ _ => Iff.rfl⟩
    | neg a iha =>
      obtain ⟨ψ, hψ⟩ := iha
      exact ⟨ψ.neg, fun v hv => not_congr (hψ v hv)⟩
    | and a b iha ihb =>
      obtain ⟨ψa, hψa⟩ := iha; obtain ⟨ψb, hψb⟩ := ihb
      exact ⟨ψa.and ψb, fun v hv => and_congr (hψa v hv) (hψb v hv)⟩
    | all a iha =>
      obtain ⟨ψ, hψ⟩ := iha
      have hstep : ∀ {β : Type} (a' : Formula (Option β)) (ψ : Formula (Option (Option β)))
          (hψ : ∀ (v : Option β → V), (∀ i, v i ∈ vRank κ) →
            (a'.sat (vRank κ) v ↔ ψ.sat (vRank (succ (succ κ))) (extendEnv v (vRank κ)))),
          ∃ χ : Formula (Option β), ∀ (v : β → V), (∀ i, v i ∈ vRank κ) →
            ((Formula.all a').sat (vRank κ) v ↔ χ.sat (vRank (succ (succ κ))) (extendEnv v (vRank κ))) := by
        intro β a' ψ' hψ'
        let swap : Option (Option β) → Option (Option β) := fun o => match o with
          | none => some none
          | some none => none
          | some (some i) => some (some i)
        refine ⟨Formula.all ((Formula.mem none (some none)).imp (ψ'.mapVar swap)), fun v hv => ?_⟩
        simp only [Formula.sat, Formula.sat_imp, Formula.sat_mapVar]
        constructor
        · intro hall x _ hxV
          have hext : (fun o => extendEnv (extendEnv v (vRank κ)) x (swap o)) =
              extendEnv (extendEnv v x) (vRank κ) := by
            funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
          rw [hext]
          exact (hψ' (extendEnv v x) (fun o => match o with | none => hxV | some i => hv i)).mp (hall x hxV)
        · intro hall x hxV
          have hxM2 : x ∈ vRank (succ (succ κ)) := hM2 _ hv0M x hxV
          have hext : (fun o => extendEnv (extendEnv v (vRank κ)) x (swap o)) =
              extendEnv (extendEnv v x) (vRank κ) := by
            funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
          have h1 := hall x hxM2 hxV
          rw [hext] at h1
          exact (hψ' (extendEnv v x) (fun o => match o with | none => hxV | some i => hv i)).mpr h1
      exact hstep a ψ hψ
  let q0 := graph (vRank κ) (app q)
  have dq : T₁ (app q) := by definable
  have hq0_app : ∀ x, x ∈ vRank κ → app q0 x = app q x := fun _ hx => app_graph dq hx
  have hq0_closed : ∀ x, x ∈ vRank κ → app q x ∈ vRank κ := fun x hx => by
    have h1 := (ee.preserves (hM2 _ hv0M x hx) hv0M).mp hx
    rwa [hqv0] at h1
  have eq0 : Elementary (vRank κ) q0 := by
    refine ⟨isFun_graph dq hq0_closed, fun φ v hv => ?_⟩
    obtain ⟨ψ, hψ⟩ := hrel φ
    have h1 := hψ v hv
    have h2 := hψ (fun i => app q0 (v i)) (fun i => hq0_app (v i) (hv i) ▸ hq0_closed (v i) (hv i))
    have h3 := ee.2 ψ (extendEnv v (vRank κ)) (fun o => match o with
      | none => hv0M | some i => hM2 _ hv0M _ (hv i))
    have hfun : (fun o => app q (extendEnv v (vRank κ) o)) =
        extendEnv (fun i => app q0 (v i)) (vRank κ) := by
      funext o; cases o with
      | none => exact hqv0
      | some i => exact (hq0_app (v i) (hv i)).symm
    rw [hfun] at h3
    exact h1.trans (h3.trans h2.symm)
  have cqc0 : CriticalAt q0 c := by
    refine ⟨cqc.1, ?_, fun x hx => ?_⟩
    · rw [hq0_app c (ord_mem_vRank cκ.ord hcκ)]; exact cqc.2.1
    · rw [hq0_app x (ord_mem_vRank cκ.ord (cκ.ord.mem_trans hcκ hx))]; exact cqc.2.2 x hx
  have hSM2 : S ∈ vRank (succ (succ κ)) := by
    refine (mem_vRank_succ_iff cκ.ord.succ).mpr fun A hA => ?_
    exact (mem_vRank_succ_iff cκ.ord).mpr fun x hx => ord_mem_vRank cκ.ord ((mem_pow.mp (hS A hA)) x hx)
  have hqA_eq : ∀ A, A ∈ pow κ → app q A = liftFun κ q0 A := by
    intro A hAp
    have hA : A ⊆ κ := mem_pow.mp hAp
    have hAM2 : A ∈ vRank (succ (succ κ)) :=
      vRank_mono_mem cκ.ord.succ.succ (self_mem_succ (succ κ)) A
        ((mem_vRank_succ_iff cκ.ord).mpr fun x hx => ord_mem_vRank cκ.ord (hA x hx))
    have hκM2 : κ ∈ vRank (succ (succ κ)) :=
      ord_mem_vRank cκ.ord.succ.succ (mem_succ.mpr (.inl (self_mem_succ κ)))
    have hqA_sub : app q A ⊆ κ := by
      have h1 := (ee.sub_iff hM2 hM2 hAM2 hκM2).mp hA
      rwa [hqκ] at h1
    have hqcap : ∀ ξ, ξ ∈ κ → app q (cap A ξ) = cap (app q A) (app q ξ) := fun ξ hξ => by
      have hξM2 : ξ ∈ vRank (succ (succ κ)) := hM2 _ hκM2 ξ hξ
      have hCM2 : cap A ξ ∈ vRank (succ (succ κ)) :=
        vRank_mono_mem cκ.ord.succ.succ (self_mem_succ (succ κ)) _
          ((mem_vRank_succ_iff cκ.ord).mpr fun z hz => ord_mem_vRank cκ.ord (hA z (mem_cap.mp hz).1))
      let capF : Formula (Fin 3) :=
        Formula.all ((Formula.mem none (some ⟨2, by omega⟩)).equiv
          ((Formula.mem none (some ⟨0, by omega⟩)).and (Formula.mem none (some ⟨1, by omega⟩))))
      let v3 : Fin 3 → V := fun k => match k with | ⟨0, _⟩ => A | ⟨1, _⟩ => ξ | ⟨2, _⟩ => cap A ξ
      have hv3 : ∀ k, v3 k ∈ vRank (succ (succ κ)) := fun k => match k with
        | ⟨0, _⟩ => hAM2 | ⟨1, _⟩ => hξM2 | ⟨2, _⟩ => hCM2
      have hsat : capF.sat (vRank (succ (succ κ))) v3 := by
        simp only [capF, Formula.sat, Formula.sat_equiv, extendEnv, v3]
        intro z _; exact mem_cap
      have hqsat := (ee.2 capF v3 hv3).mp hsat
      simp only [capF, Formula.sat, Formula.sat_equiv, extendEnv, v3] at hqsat
      apply ext; intro z; rw [mem_cap]
      by_cases hzM2 : z ∈ vRank (succ (succ κ))
      · exact hqsat z hzM2
      · exact ⟨fun h => (hzM2 (hM2 _ (ee.1.app hCM2) z h)).elim,
               fun ⟨h, _⟩ => (hzM2 (hM2 _ (ee.1.app hAM2) z h)).elim⟩
    apply ext; intro z
    rw [mem_liftFun]
    constructor
    · intro hz
      have hzκ : z ∈ κ := hqA_sub z hz
      have hsz : succ z ∈ κ := cκ.limit z hzκ
      have hz_lt : z ∈ app q (succ z) := by
        rcases (eq0.vRank_props cκ).1 (succ z) hsz |>.2 with h | h
        · rw [← hq0_app _ (ord_mem_vRank cκ.ord hsz), ← h]; exact self_mem_succ z
        · rw [hq0_app _ (ord_mem_vRank cκ.ord hsz)] at h
          exact (cκ.ord.mem (hq0_app _ (ord_mem_vRank cκ.ord hsz) ▸ (eq0.vRank_props cκ).1 (succ z) hsz |>.1)).mem_trans h (self_mem_succ z)
      refine ⟨succ z, hsz, ?_⟩
      have hcapV : cap A (succ z) ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hsz) (fun _ h => (mem_cap.mp h).2)
      rw [hq0_app _ hcapV, hqcap (succ z) hsz, mem_cap]
      exact ⟨hz, hz_lt⟩
    · rintro ⟨ξ, hξ, hz⟩
      have hcapV : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
      rw [hq0_app _ hcapV, hqcap ξ hξ, mem_cap] at hz
      exact hz.1
  refine ⟨q0, c, eq0, cqc0, hcκ, fun A hAp => ?_⟩
  have hAM2 : A ∈ vRank (succ (succ κ)) :=
    vRank_mono_mem cκ.ord.succ.succ (self_mem_succ (succ κ)) A
      ((mem_vRank_succ_iff cκ.ord).mpr fun x hx => ord_mem_vRank cκ.ord ((mem_pow.mp hAp) x hx))
  have h1 := ee.preserves hAM2 hSM2
  rw [hqS, hqA_eq A hAp] at h1
  exact h1

/-! ### Coding `ω`-sequences of subsets of `P(κ)` into a SINGLE `S* ⊆ P(κ)` -/

def doubleFn : V := omegaRec ∅ (fun x => succ (succ x))
def double (n : V) : V := app doubleFn n
def odd (n : V) : V := succ (double n)
def embedBase (α : V) : V := ifSet (α ∈ omega V) (double α) α
def codeSubset (n A : V) : V := bin (up (odd n) (odd n)) (repl A embedBase)

theorem double_zero : double (∅ : V) = ∅ :=
  omegaRec_zero (f := fun x => succ (succ x)) (by definable)

theorem double_succ {n : V} (hn : n ∈ omega V) : double (succ n) = succ (succ (double n)) :=
  omegaRec_succ (f := fun x => succ (succ x)) (by definable) hn

theorem double_mem_omega {n : V} (hn : n ∈ omega V) : double n ∈ omega V :=
  omegaRec_closed (f := fun x => succ (succ x)) (by definable) empty_mem_omega
    (fun _ hy => succ_mem_omega (succ_mem_omega hy)) n hn

theorem odd_mem_omega {n : V} (hn : n ∈ omega V) : odd n ∈ omega V :=
  succ_mem_omega (double_mem_omega hn)

theorem double_odd_order : ∀ m, m ∈ omega V → ∀ n, n ∈ m →
    double n ∈ double m ∧ odd n ∈ double m ∧ double n ∈ odd m ∧ odd n ∈ odd m := by
  refine omega_induction (fun m => ∀ n, n ∈ m →
      double n ∈ double m ∧ odd n ∈ double m ∧ double n ∈ odd m ∧ odd n ∈ odd m)
    (by unfold double doubleFn odd; definable) (fun n hn => (not_mem_empty n hn).elim) ?_
  intro k hk ih n hnk
  have odsk : Ord (double (succ k)) := ord_omega.mem (double_mem_omega (succ_mem_omega hk))
  have dsk : double (succ k) = succ (odd k) := double_succ hk
  have hstep : ∀ x, x ∈ double (succ k) → x ∈ odd (succ k) := fun x hx =>
    mem_succ.mpr (.inl hx)
  rcases mem_succ.mp hnk with hlt | hnk_eq
  · obtain ⟨h1, h2, _, _⟩ := ih n hlt
    have hdk_in : double k ∈ double (succ k) := by
      rw [dsk]; exact mem_succ.mpr (.inl (self_mem_succ _))
    have hdn : double n ∈ double (succ k) := odsk.mem_trans hdk_in h1
    have hon : odd n ∈ double (succ k) := odsk.mem_trans hdk_in h2
    exact ⟨hdn, hon, hstep _ hdn, hstep _ hon⟩
  · rw [hnk_eq]
    have hdn : double k ∈ double (succ k) := by
      rw [dsk]; exact mem_succ.mpr (.inl (self_mem_succ _))
    have hon : odd k ∈ double (succ k) := by
      rw [dsk]; exact self_mem_succ _
    exact ⟨hdn, hon, hstep _ hdn, hstep _ hon⟩

theorem double_ne_odd {n m : V} (hn : n ∈ omega V) (hm : m ∈ omega V) : double n ≠ odd m := by
  intro heq
  rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with h | rfl | h
  · exact mem_not_self _ (heq ▸ (double_odd_order m hm n h).2.2.1)
  · have h1 : double n ∈ odd n := self_mem_succ (double n)
    rw [heq] at h1
    exact mem_not_self _ h1
  · exact mem_not_self _ (heq.symm ▸ (double_odd_order n hn m h).2.1)

theorem double_inj {n m : V} (hn : n ∈ omega V) (hm : m ∈ omega V) (h : double n = double m) : n = m := by
  rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with hlt | heq | hgt
  · exact (mem_not_self _ (h ▸ (double_odd_order m hm n hlt).1)).elim
  · exact heq
  · exact (mem_not_self _ (h.symm ▸ (double_odd_order n hn m hgt).1)).elim

theorem odd_inj {n m : V} (hn : n ∈ omega V) (hm : m ∈ omega V) (h : odd n = odd m) : n = m := by
  rcases (ord_omega.mem hn).trichotomy (ord_omega.mem hm) with hlt | heq | hgt
  · exact (mem_not_self _ (h ▸ (double_odd_order m hm n hlt).2.2.2)).elim
  · exact heq
  · exact (mem_not_self _ (h.symm ▸ (double_odd_order n hn m hgt).2.2.2)).elim

theorem embedBase_ne_odd {α n : V} (hn : n ∈ omega V) : embedBase α ≠ odd n := by
  unfold embedBase
  by_cases hα : α ∈ omega V
  · rw [ifSet_pos hα]; exact double_ne_odd hα hn
  · rw [ifSet_neg hα]; intro heq; exact hα (heq.symm ▸ odd_mem_omega hn)

theorem embedBase_inj {α β : V} (h : embedBase α = embedBase β) : α = β := by
  unfold embedBase at h
  by_cases hα : α ∈ omega V <;> by_cases hβ : β ∈ omega V
  · rw [ifSet_pos hα, ifSet_pos hβ] at h; exact double_inj hα hβ h
  · rw [ifSet_pos hα, ifSet_neg hβ] at h; exact (hβ (h ▸ double_mem_omega hα)).elim
  · rw [ifSet_neg hα, ifSet_pos hβ] at h; exact (hα (h.symm ▸ double_mem_omega hβ)).elim
  · rw [ifSet_neg hα, ifSet_neg hβ] at h; exact h

theorem codeSubset_sub {κ n A : V} (cκ : ClosedRank κ) (hn : n ∈ omega V) (hA : A ⊆ κ) :
    codeSubset n A ⊆ κ := by
  intro x hx
  rcases mem_bin.mp hx with h1 | h2
  · rcases mem_up.mp h1 with rfl | rfl <;> exact cκ.ord.mem_trans cκ.omega_mem (odd_mem_omega hn)
  · obtain ⟨α, hαA, rfl⟩ := (mem_repl (by unfold embedBase double doubleFn; definable)).mp h2
    unfold embedBase
    by_cases hαω : α ∈ omega V
    · rw [ifSet_pos hαω]; exact cκ.ord.mem_trans cκ.omega_mem (double_mem_omega hαω)
    · rw [ifSet_neg hαω]; exact hA α hαA

theorem codeSubset_inj {n m A B : V} (hn : n ∈ omega V) (hm : m ∈ omega V)
    (heq : codeSubset n A = codeSubset m B) : n = m ∧ A = B := by
  have dE : T₁ (embedBase (V := V)) := by unfold embedBase double doubleFn; definable
  have hon : odd n ∈ codeSubset m B := by
    rw [← heq]; exact mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))
  have hnm : n = m := by
    rcases mem_bin.mp hon with h1 | h2
    · rcases mem_up.mp h1 with h | h <;> exact odd_inj hn hm h
    · obtain ⟨α, _, hα⟩ := (mem_repl dE).mp h2
      exact (embedBase_ne_odd hn hα.symm).elim
  subst hnm
  refine ⟨rfl, ext fun α => ?_⟩
  have hmem : ∀ C, embedBase α ∈ codeSubset n C ↔ α ∈ C := fun C => by
    unfold codeSubset
    rw [mem_bin, mem_up, mem_repl dE]
    constructor
    · rintro ((h | h) | ⟨β, hβ, heq'⟩)
      · exact (embedBase_ne_odd hn h).elim
      · exact (embedBase_ne_odd hn h).elim
      · exact embedBase_inj heq'.symm ▸ hβ
    · intro hα; exact .inr ⟨α, hα, rfl⟩
  rw [← hmem A, ← hmem B, heq]

theorem liftFun_codeSubset {κ q n A : V} (cκ : ClosedRank κ)
    (eq : Elementary (vRank κ) q) (hn : n ∈ omega V) (hA : A ⊆ κ) :
    liftFun κ q (codeSubset n A) = codeSubset n (liftFun κ q A) := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  obtain ⟨_, hω_fix, _⟩ := eq.vRank_props cκ
  have dE : T₁ (embedBase (V := V)) := by unfold embedBase double doubleFn; definable
  have hDF_fun : IsFun doubleFn (omega V) (omega V) :=
    isFun_graph (by definable) fun k hk => by
      rw [← app_recGraph (R := fun u v => u ∈ v) (by definable) (by unfold omegaStep; definable) hk]
      exact double_mem_omega hk
  have hDF_M : doubleFn ∈ vRank κ := ((InBase.omega hM).fun_inBase (InBase.omega hM) hDF_fun).mem
  have hbin_ω : ∀ α, α ∈ κ → bin α (omega V) ∈ κ := fun α hα => by
    rcases (cκ.ord.mem hα).trichotomy ord_omega with h | heq0 | h
    · have heq : bin α (omega V) = omega V := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim (fun h1 => ord_omega.mem_trans h h1) id, Or.inr⟩
      rw [heq]; exact cκ.omega_mem
    · have heq : bin α (omega V) = omega V := ext fun z => by rw [heq0, mem_bin, or_self]
      rw [heq]; exact cκ.omega_mem
    · have heq : bin α (omega V) = α := ext fun z => by
        rw [mem_bin]; exact ⟨fun hz => hz.elim id (fun h1 => (cκ.ord.mem hα).mem_trans h h1), Or.inl⟩
      rw [heq]; exact hα
  have hq_code : ∀ B, B ∈ vRank κ → B ⊆ κ → app q (codeSubset n B) = codeSubset n (app q B) := by
    intro B hBM _
    have hCBM : codeSubset n B ∈ vRank κ := by
      obtain ⟨α, hα, hBα⟩ := (mem_vRank_iff cκ.ord).mp hBM
      let γ := bin α (omega V)
      have hγκ : γ ∈ κ := hbin_ω α hα
      have hγM : vRank γ ∈ vRank κ := vRank_mem_vRank cκ.ord hγκ
      refine (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hγM fun x hx => ?_
      rcases mem_bin.mp hx with h1 | h2
      · rcases mem_up.mp h1 with rfl | rfl <;>
          exact ord_mem_vRank (cκ.ord.mem hγκ) (mem_bin.mpr (.inr (odd_mem_omega hn)))
      · obtain ⟨β, hβB, rfl⟩ := (mem_repl dE).mp h2
        unfold embedBase
        by_cases hβω : β ∈ omega V
        · rw [ifSet_pos hβω]
          exact ord_mem_vRank (cκ.ord.mem hγκ) (mem_bin.mpr (.inr (double_mem_omega hβω)))
        · rw [ifSet_neg hβω]
          exact vRank_mono_sub (cκ.ord.mem hα) (cκ.ord.mem hγκ) (fun _ h => mem_bin.mpr (.inl h)) β (hBα β hβB)
    let CodeP : V → V → V → V → Prop := fun M n0 B0 C0 =>
      ∃ ω, ω ∈ M ∧ ω = omega V ∧
      ∃ df, df ∈ M ∧ IsFun df ω ω ∧ (∃ e, e ∈ M ∧ e = ∅ ∧ op e e ∈ df) ∧
        (∀ k, k ∈ ω → ∀ d, d ∈ M → op k d ∈ df → ∀ sk, sk ∈ M → sk = succ k →
          ∀ d1, d1 ∈ M → d1 = succ d → ∀ d2, d2 ∈ M → d2 = succ d1 → op sk d2 ∈ df) ∧
      ∃ dn, dn ∈ M ∧ op n0 dn ∈ df ∧ ∃ on0, on0 ∈ M ∧ on0 = succ dn ∧
      ∀ y, y ∈ M → (y ∈ C0 ↔ y = on0 ∨ ∃ α, α ∈ B0 ∧
        ((α ∈ ω ∧ op α y ∈ df) ∨ (α ∉ ω ∧ y = α)))
    have dCodeP : UP IsVModel (Ctx.nil V).more.more.more (fun M i => CodeP M i.1.1.2 i.1.2 i.2) := by
      unfold CodeP
      refine .ex (.and (UP.isOmega isVModel_trans .last)
        (.ex (.and (UP.isFun isVModel_trans .last UT.last.old UT.last.old)
          (.and (.ex (.and (UP.isEmpty isVModel_trans .last) (UP.opMem isVModel_trans .last .last UT.last.old)))
            (.and (UP.ball isVModel_trans UT.last.old (.all (.imp (UP.opMem isVModel_trans UT.last.old .last UT.last.old.old)
                (.all (.imp (UP.isSucc isVModel_trans UT.last.old.old .last)
                  (.all (.imp (UP.isSucc isVModel_trans UT.last.old.old .last)
                    (.all (.imp (UP.isSucc isVModel_trans UT.last.old .last)
                      (UP.opMem isVModel_trans UT.last.old.old .last UT.last.old.old.old.old.old))))))))))
              (.ex (.and (UP.opMem isVModel_trans UT.last.old.old.old.old.old .last UT.last.old)
                (.ex (.and (UP.isSucc isVModel_trans UT.last.old .last)
                  (.all (.iff (.mem .last UT.last.old.old.old.old.old)
                    (.or (.eq .last UT.last.old)
                      (UP.bex isVModel_trans UT.last.old.old.old.old.old.old
                        (.or (.and (.mem .last UT.last.old.old.old.old.old)
                            (UP.opMem isVModel_trans .last UT.last.old UT.last.old.old.old.old))
                          (.and (.neg (.mem .last UT.last.old.old.old.old.old))
                            (.eq UT.last.old .last))))))))))))))))
    have hCodeP_iff : ∀ B0 C0, B0 ∈ vRank κ → C0 ∈ vRank κ → (CodeP (vRank κ) n B0 C0 ↔ C0 = codeSubset n B0) := by
      intro B0 C0 hB0M hC0M
      have hdf_eq : ∀ df, df ∈ vRank κ → IsFun df (omega V) (omega V) → op ∅ ∅ ∈ df →
          (∀ k, k ∈ omega V → ∀ d, d ∈ vRank κ → op k d ∈ df → ∀ sk, sk ∈ vRank κ → sk = succ k →
            ∀ d1, d1 ∈ vRank κ → d1 = succ d → ∀ d2, d2 ∈ vRank κ → d2 = succ d1 → op sk d2 ∈ df) →
          df = doubleFn := by
        intro df _ hfun h0 hstep
        apply IsFun.ext hfun hDF_fun
        refine omega_induction (fun k => app df k = app doubleFn k) (by definable) ?_ ?_
        · rw [(hfun.op_mem.mp h0).2.symm]; exact double_zero.symm
        · intro k hk ih
          have hdM : app df k ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (hfun.app hk))
          have hskM : succ k ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (succ_mem_omega hk))
          have hd1M : succ (app df k) ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (succ_mem_omega (hfun.app hk)))
          have hd2M : succ (succ (app df k)) ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (succ_mem_omega (succ_mem_omega (hfun.app hk))))
          have hop := hstep k hk _ hdM (hfun.op_mem.mpr ⟨hk, rfl⟩) _ hskM rfl _ hd1M rfl _ hd2M rfl
          have h1 := (hfun.op_mem.mp hop).2.symm
          rw [h1, ih]; exact (double_succ hk).symm
      constructor
      · rintro ⟨_, _, rfl, df, hdfM, hdfF, ⟨_, _, rfl, hdf0⟩, hstep, dn, _, hdn, on0, _, hon0, hall⟩
        have hdfeq : df = doubleFn := hdf_eq df hdfM hdfF hdf0 hstep
        subst hdfeq
        have hdneq : dn = double n := (hDF_fun.op_mem.mp hdn).2
        have honeq : on0 = odd n := hon0.trans (congrArg succ hdneq)
        subst honeq
        apply ext; intro y
        unfold codeSubset; rw [mem_bin, mem_up, mem_repl dE]
        by_cases hyM : y ∈ vRank κ
        · rw [hall y hyM]
          constructor
          · rintro (rfl | ⟨α, hαB, ⟨hαω, hop⟩ | ⟨hαn, hyα⟩⟩)
            · exact .inl (.inl rfl)
            · refine .inr ⟨α, hαB, ?_⟩
              unfold embedBase; rw [ifSet_pos hαω]; exact (hDF_fun.op_mem.mp hop).2
            · refine .inr ⟨α, hαB, ?_⟩
              unfold embedBase; rw [ifSet_neg hαn, hyα]
          · rintro ((rfl | rfl) | ⟨α, hαB, rfl⟩)
            · exact .inl rfl
            · exact .inl rfl
            · right; refine ⟨α, hαB, ?_⟩
              unfold embedBase
              by_cases hαω : α ∈ omega V
              · rw [ifSet_pos hαω]; exact .inl ⟨hαω, hDF_fun.op_mem.mpr ⟨hαω, rfl⟩⟩
              · rw [ifSet_neg hαω]; exact .inr ⟨hαω, rfl⟩
        · constructor
          · intro hyC; exact (hyM (hM.trans _ hC0M y hyC)).elim
          · rintro ((rfl | rfl) | ⟨α, hαB, rfl⟩)
            · exact (hyM (ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (odd_mem_omega hn)))).elim
            · exact (hyM (ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (odd_mem_omega hn)))).elim
            · unfold embedBase at hyM
              by_cases hαω : α ∈ omega V
              · rw [ifSet_pos hαω] at hyM
                exact (hyM (ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (double_mem_omega hαω)))).elim
              · rw [ifSet_neg hαω] at hyM
                exact (hyM (hM.trans _ hB0M α hαB)).elim
      · rintro rfl
        refine ⟨omega V, (InBase.omega hM).mem, rfl, doubleFn, hDF_M, hDF_fun,
          ⟨∅, (InBase.empty hM).mem, rfl, hDF_fun.op_mem.mpr ⟨empty_mem_omega, double_zero.symm⟩⟩,
          ?_, double n, ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (double_mem_omega hn)),
          hDF_fun.op_mem.mpr ⟨hn, rfl⟩,
          odd n, ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem (odd_mem_omega hn)), rfl, ?_⟩
        · intro k hk d _ hd sk _ hsk d1 _ hd1 d2 _ hd2
          have hdeq : d = double k := (hDF_fun.op_mem.mp hd).2
          rw [hsk, hd2, hd1, hdeq]
          exact hDF_fun.op_mem.mpr ⟨succ_mem_omega hk, (double_succ hk).symm⟩
        · intro y _
          unfold codeSubset; rw [mem_bin, mem_up, mem_repl dE]
          constructor
          · rintro ((rfl | rfl) | ⟨α, hαB, rfl⟩)
            · exact .inl rfl
            · exact .inl rfl
            · right; refine ⟨α, hαB, ?_⟩
              unfold embedBase
              by_cases hαω : α ∈ omega V
              · rw [ifSet_pos hαω]; exact .inl ⟨hαω, hDF_fun.op_mem.mpr ⟨hαω, rfl⟩⟩
              · rw [ifSet_neg hαω]; exact .inr ⟨hαω, rfl⟩
          · rintro (rfl | ⟨α, hαB, ⟨hαω, hop⟩ | ⟨hαn, hyα⟩⟩)
            · exact .inl (.inl rfl)
            · refine .inr ⟨α, hαB, ?_⟩
              unfold embedBase; rw [ifSet_pos hαω]; exact (hDF_fun.op_mem.mp hop).2
            · refine .inr ⟨α, hαB, ?_⟩
              unfold embedBase; rw [ifSet_neg hαn, hyα]
    have hnM : n ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem hn)
    have h1 := (UP.emb3 dCodeP hM hM ee hnM hBM hCBM).mp ((hCodeP_iff B (codeSubset n B) hBM hCBM).mpr rfl)
    rw [hω_fix n hn] at h1
    exact (hCodeP_iff (app q B) (app q (codeSubset n B)) (ee.1.app hBM) (ee.1.app hCBM)).mp h1
  have hcap_code : ∀ ξ, ξ ∈ κ → omega V ⊆ ξ → cap (codeSubset n A) ξ = codeSubset n (cap A ξ) := by
    intro ξ hξ hωξ
    apply ext; intro y
    unfold codeSubset; rw [mem_cap, mem_bin, mem_bin, mem_up, mem_repl dE, mem_repl dE]
    constructor
    · rintro ⟨(rfl | rfl) | ⟨α, hαA, rfl⟩, hyξ⟩
      · exact .inl (.inl rfl)
      · exact .inl (.inl rfl)
      · refine .inr ⟨α, mem_cap.mpr ⟨hαA, ?_⟩, rfl⟩
        unfold embedBase at hyξ
        by_cases hαω : α ∈ omega V
        · exact hωξ α hαω
        · rw [ifSet_neg hαω] at hyξ; exact hyξ
    · rintro ((rfl | rfl) | ⟨α, hα, rfl⟩)
      · exact ⟨.inl (.inl rfl), hωξ _ (odd_mem_omega hn)⟩
      · exact ⟨.inl (.inl rfl), hωξ _ (odd_mem_omega hn)⟩
      · obtain ⟨hαA, hαξ⟩ := mem_cap.mp hα
        refine ⟨.inr ⟨α, hαA, rfl⟩, ?_⟩
        unfold embedBase
        by_cases hαω : α ∈ omega V
        · rw [ifSet_pos hαω]; exact hωξ _ (double_mem_omega hαω)
        · rw [ifSet_neg hαω]; exact hαξ
  apply ext; intro y
  have hrhs : y ∈ codeSubset n (liftFun κ q A) ↔ (y = odd n ∨ y = odd n) ∨ ∃ α, α ∈ liftFun κ q A ∧ y = embedBase α := by
    unfold codeSubset; rw [mem_bin, mem_up, mem_repl dE]
  rw [mem_liftFun, hrhs]
  constructor
  · rintro ⟨ξ, hξ, hy⟩
    let ξ' := bin ξ (omega V)
    have hξ'κ : ξ' ∈ κ := hbin_ω ξ hξ
    have hsub1 : cap (codeSubset n A) ξ ⊆ cap (codeSubset n A) ξ' := fun z hz =>
      mem_cap.mpr ⟨(mem_cap.mp hz).1, mem_bin.mpr (.inl (mem_cap.mp hz).2)⟩
    have hM1 : cap (codeSubset n A) ξ ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
    have hM2 : cap (codeSubset n A) ξ' ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ'κ) (fun _ h => (mem_cap.mp h).2)
    have hy' : y ∈ app q (cap (codeSubset n A) ξ') :=
      (ee.sub_iff hM.trans hM.trans hM1 hM2).mp hsub1 y hy
    rw [hcap_code ξ' hξ'κ (fun _ h => mem_bin.mpr (.inr h))] at hy'
    have hAξ'M : cap A ξ' ∈ vRank κ :=
      (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ'κ) (fun _ h => (mem_cap.mp h).2)
    rw [hq_code (cap A ξ') hAξ'M (fun z hz => hA z (mem_cap.mp hz).1)] at hy'
    rcases mem_bin.mp hy' with h1 | h2
    · exact .inl (mem_up.mp h1)
    · obtain ⟨α, hα, rfl⟩ := (mem_repl dE).mp h2
      exact .inr ⟨α, mem_liftFun.mpr ⟨ξ', hξ'κ, hα⟩, rfl⟩
  · rintro ((rfl | rfl) | ⟨α, hα, rfl⟩)
    · refine ⟨omega V, cκ.omega_mem, ?_⟩
      rw [hcap_code (omega V) cκ.omega_mem (fun _ h => h)]
      have hAωM : cap A (omega V) ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord cκ.omega_mem) (fun _ h => (mem_cap.mp h).2)
      rw [hq_code (cap A (omega V)) hAωM (fun z hz => hA z (mem_cap.mp hz).1)]
      exact mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))
    · refine ⟨omega V, cκ.omega_mem, ?_⟩
      rw [hcap_code (omega V) cκ.omega_mem (fun _ h => h)]
      have hAωM : cap A (omega V) ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord cκ.omega_mem) (fun _ h => (mem_cap.mp h).2)
      rw [hq_code (cap A (omega V)) hAωM (fun z hz => hA z (mem_cap.mp hz).1)]
      exact mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))
    · obtain ⟨ξ, hξ, hαξ⟩ := mem_liftFun.mp hα
      let ξ' := bin ξ (omega V)
      have hξ'κ : ξ' ∈ κ := hbin_ω ξ hξ
      have hAξM : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
      have hAξ'M : cap A ξ' ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ'κ) (fun _ h => (mem_cap.mp h).2)
      have hαξ' : α ∈ app q (cap A ξ') :=
        (ee.sub_iff hM.trans hM.trans hAξM hAξ'M).mp
          (fun z hz => mem_cap.mpr ⟨(mem_cap.mp hz).1, mem_bin.mpr (.inl (mem_cap.mp hz).2)⟩) α hαξ
      refine ⟨ξ', hξ'κ, ?_⟩
      rw [hcap_code ξ' hξ'κ (fun _ h => mem_bin.mpr (.inr h)),
          hq_code (cap A ξ') hAξ'M (fun z hz => hA z (mem_cap.mp hz).1)]
      exact mem_bin.mpr (.inr ((mem_repl dE).mpr ⟨α, hαξ', rfl⟩))

/-- 10-line diagonal fixed-ultrafilter lemma: if `q^+` preserves `D ∈ KW κ κ`, then `movedSet q κ ∉ D`. -/
theorem Pass_of_lift_preserves {κ q D : V} (cκ : ClosedRank κ)
    (eq : Elementary (vRank κ) q) (hD : D ∈ KW κ κ)
    (hpres : ∀ A, A ∈ pow κ → (A ∈ D ↔ liftFun κ q A ∈ D)) :
    movedSet q κ ∉ D := by
  have uD := ultra_of_mem_KW hD
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have hcap_q : ∀ x y, x ∈ vRank κ → y ∈ vRank κ → app q (cap x y) = cap (app q x) (app q y) :=
    fun x y hx hy => ee.isV_cap hM hM hx hy (IsClosedV.inBase ⟨κ, cκ, rfl⟩ hx).cap.mem
  let stepDiag : V → V → V := fun x g =>
    ifSet (x ∈ app q (sep x (fun y => op y (succ ∅) ∈ g))) ∅ (succ ∅)
  have dstep : T₂ stepDiag := by unfold stepDiag; definable
  let G := recGraph κ (fun x y => x ∈ y) stepDiag
  let A := sep κ (fun x => app G x = succ ∅)
  have hA_sub : A ⊆ κ := fun _ hx => ((mem_sep (by definable)).mp hx).1
  have hA_mem : ∀ x, x ∈ A ↔ x ∈ κ ∧ app G x = succ ∅ := fun _ => mem_sep (by definable)
  have hG_rec : ∀ x, x ∈ κ → app G x = stepDiag x G := fun x hx =>
    (mem_wfOn κ).rec_eq (by definable) dstep (fun y hy u v he => by
      have hsep : sep y (fun z => op z (succ ∅) ∈ u) = sep y (fun z => op z (succ ∅) ∈ v) := by
        apply ext; intro z; rw [mem_sep (by definable), mem_sep (by definable)]
        exact and_congr_right fun hzy => he z (cκ.ord.mem_trans hy hzy) hzy (succ ∅)
      dsimp only [stepDiag]; rw [hsep]) hx
  have hsep_eq : ∀ x, x ∈ κ → sep x (fun y => op y (succ ∅) ∈ G) = cap A x := by
    intro x hx
    have dt : T₁ (recVal κ (fun u v => u ∈ v) stepDiag) :=
      defRecVal κ (R := fun u v => u ∈ v) (by definable) dstep
    apply ext; intro y
    rw [mem_sep (by definable), mem_cap, hA_mem]
    constructor
    · rintro ⟨hyx, hop⟩
      have hyκ := cκ.ord.mem_trans hx hyx
      have hval : app G y = succ ∅ := by
        have h1 := ((op_mem_graph dt).mp hop).2
        rw [← app_recGraph (R := fun u v => u ∈ v) (by definable) dstep hyκ] at h1
        exact h1.symm
      exact ⟨⟨hyκ, hval⟩, hyx⟩
    · rintro ⟨⟨hyκ, hval⟩, hyx⟩
      refine ⟨hyx, (op_mem_graph dt).mpr ⟨hyκ, ?_⟩⟩
      rw [← app_recGraph (R := fun u v => u ∈ v) (by definable) dstep hyκ]
      exact hval.symm
  have hdiag : ∀ x, x ∈ κ → (x ∈ A ↔ x ∉ app q (cap A x)) := by
    intro x hx
    rw [hA_mem, hG_rec x hx]
    dsimp only [stepDiag]
    rw [hsep_eq x hx]
    by_cases h : x ∈ app q (cap A x)
    · rw [ifSet_pos h]
      refine ⟨fun ⟨_, heq⟩ => ?_, fun hnot => (hnot h).elim⟩
      exact (not_mem_empty ∅ (heq.symm ▸ self_mem_succ ∅)).elim
    · rw [ifSet_neg h]; exact ⟨fun _ => h, fun _ => ⟨hx, rfl⟩⟩
  have hflip : ∀ x, x ∈ movedSet q κ → (x ∈ liftFun κ q A ↔ x ∉ A) := by
    intro x hx
    obtain ⟨hxκ, hxlt⟩ := mem_movedSet.mp hx
    rw [hdiag x hxκ, Classical.not_not, mem_liftFun]
    constructor
    · rintro ⟨ξ, hξ, hxξ⟩
      have hAξM : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 (ord_mem_vRank cκ.ord hξ) (fun _ h => (mem_cap.mp h).2)
      have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord hxκ
      have hAxM : cap A x ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hxM (fun _ h => (mem_cap.mp h).2)
      have h1 : x ∈ cap (app q (cap A ξ)) (app q x) := mem_cap.mpr ⟨hxξ, hxlt⟩
      rw [← hcap_q _ _ hAξM hxM] at h1
      have hsub : cap (cap A ξ) x ⊆ cap A x := fun z hz =>
        mem_cap.mpr ⟨(mem_cap.mp (mem_cap.mp hz).1).1, (mem_cap.mp hz).2⟩
      have hM0 : cap (cap A ξ) x ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hAxM hsub
      exact (ee.sub_iff hM.trans hM.trans hM0 hAxM).mp hsub x h1
    · intro hxin; exact ⟨x, hxκ, hxin⟩
  intro hmvD
  have hLsub : liftFun κ q A ⊆ κ := liftFun_sub cκ eq hA_sub
  by_cases hAD : A ∈ D
  · have hLD : liftFun κ q A ∈ D := (hpres A (mem_pow.mpr hA_sub)).mp hAD
    have hcapD : cap (movedSet q κ) (cap A (liftFun κ q A)) ∈ D :=
      uD.cap_mem hmvD (uD.cap_mem hAD hLD)
    have hemp : cap (movedSet q κ) (cap A (liftFun κ q A)) = ∅ := by
      apply ext; intro x
      exact ⟨fun hx => by
        obtain ⟨hm, h1⟩ := mem_cap.mp hx
        obtain ⟨hA1, hL1⟩ := mem_cap.mp h1
        exact ((hflip x hm).mp hL1 hA1).elim,
        fun hx => (not_mem_empty x hx).elim⟩
    exact uD.not_empty (hemp ▸ hcapD)
  · have hLD : liftFun κ q A ∉ D := fun h => hAD ((hpres A (mem_pow.mpr hA_sub)).mpr h)
    have hAc : diff κ A ∈ D := (uD.diff_iff hA_sub).mpr hAD
    have hLc : diff κ (liftFun κ q A) ∈ D := (uD.diff_iff hLsub).mpr hLD
    have hcapD : cap (movedSet q κ) (cap (diff κ A) (diff κ (liftFun κ q A))) ∈ D :=
      uD.cap_mem hmvD (uD.cap_mem hAc hLc)
    have hemp : cap (movedSet q κ) (cap (diff κ A) (diff κ (liftFun κ q A))) = ∅ := by
      apply ext; intro x
      exact ⟨fun hx => by
        obtain ⟨hm, h1⟩ := mem_cap.mp hx
        obtain ⟨hA1, hL1⟩ := mem_cap.mp h1
        exact ((mem_diff.mp hL1).2 ((hflip x hm).mpr (mem_diff.mp hA1).2)).elim,
        fun hx => (not_mem_empty x hx).elim⟩
    exact uD.not_empty (hemp ▸ hcapD)

/-! ## Section 5: Theorem 3B (`no_1extendible_TR2` and `no_1extendible_P2_fixing`) & Non-Degeneracy -/

theorem no_1extendible_TR2 (κ : V) : ¬ (OneExtendible κ ∧ TR2Minus κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, htr2⟩
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  have htr_laws : TraceLaws p κ κ := by
    have hA_M : ∀ A, A ⊆ κ → A ∈ vRank (succ κ) := fun A hA =>
      (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
    have hf_M : ∀ f, IsFun f κ κ → f ∈ vRank (succ κ) := fun f hf =>
      (mem_vRank_succ_iff oκ).mpr fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hf.app hx))
    refine ⟨hpκ.symm ▸ oH, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      exact ep.isV_cap hMκ hMH (hA_M A hA) (hA_M B hB) (hA_M _ (fun _ h => hA _ (mem_cap.mp h).1))
    · intro A hA
      exact ep.isV_diff hMκ hMH hκM (hA_M A hA) (hA_M _ (fun _ h => (mem_diff.mp h).1))
    · intro f hf
      exact (ep.isV_fun hMκ hMH (hf_M f hf) hκM hκM).mp hf
    · intro f g hf hg
      have hLM : less κ f g ∈ vRank (succ κ) := hA_M _ (fun _ h => (mem_less.mp h).1)
      have hpf : IsFun (app p f) (app p κ) (app p κ) := (ep.isV_fun hMκ hMH (hf_M f hf) hκM hκM).mp hf
      have hpg : IsFun (app p g) (app p κ) (app p κ) := (ep.isV_fun hMκ hMH (hf_M g hg) hκM hκM).mp hg
      let dL : UP IsVModel (Ctx.nil V).more.more.more.more
          (fun M i => IsLessRel M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
        UP.isLessRel isVModel_trans UT.last.old.old.old UT.last.old.old UT.last.old .last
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
  have hkrFun : IsFun (kRank κ κ) (KW κ κ) H := cκ.thin.bound oκ cH.thin oH hκH
  have htr_kw : ∀ y, y ∈ H → trace p κ y ∈ KW κ κ := fun y hy =>
    trace_mem_KW htr_laws (hpκ.symm ▸ hy) (fun bad => (mem_not_self κ bad).elim)
  let F : V → V := fun y => app (kRank κ κ) (trace p κ y)
  have dF : T₁ F := by unfold F; definable
  let b := omegaRec κ F
  have hb0 : app b ∅ = κ := omegaRec_zero dF
  have hb_in : ∀ n, n ∈ omega V → app b n ∈ H :=
    omegaRec_closed dF hκH (fun y hy => hkrFun.app (htr_kw y hy))
  let s := graph (omega V) (fun n => trace p κ (app b n))
  have hs_app : ∀ n, n ∈ omega V → app s n = trace p κ (app b n) :=
    fun n hn => app_graph (by definable) hn
  have hb_step : ∀ n, n ∈ omega V → app b (succ n) = app (kRank κ κ) (app s n) := fun n hn => by
    rw [hs_app n hn]; exact omegaRec_succ dF hn
  have hs_each : ∀ n, n ∈ omega V → app s n ∈ KW κ κ := fun n hn => by
    rw [hs_app n hn]; exact htr_kw _ (hb_in n hn)
  have hs_list : ListAt κ s :=
    isFun_graph (by definable) fun n hn => KW_sub κ κ _ (htr_kw _ (hb_in n hn))
  let Sstar := sep (pow κ) (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app s n ∧ X = codeSubset n A)
  have dSstar : D₁ (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app s n ∧ X = codeSubset n A) := by
    unfold codeSubset embedBase double doubleFn odd; definable
  have hSstar_sub : Sstar ⊆ pow κ := fun _ h => ((mem_sep dSstar).mp h).1
  obtain ⟨q, c, eq, cqc, hcκ, hqpres⟩ := htr2 Sstar hSstar_sub
  have hq_pass : Pass κ s q := by
    intro n hn
    apply Pass_of_lift_preserves cκ eq (hs_each n hn)
    intro A hAp
    have hA : A ⊆ κ := mem_pow.mp hAp
    have hcAp : codeSubset n A ∈ pow κ := mem_pow.mpr (codeSubset_sub cκ hn hA)
    have hiff1 : A ∈ app s n ↔ codeSubset n A ∈ Sstar := by
      rw [mem_sep dSstar]
      constructor
      · intro hAn; exact ⟨hcAp, n, hn, A, hAn, rfl⟩
      · rintro ⟨_, m, hm, B, hBm, heq⟩
        obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq
        exact hBm
    have hiff2 : liftFun κ q A ∈ app s n ↔ codeSubset n (liftFun κ q A) ∈ Sstar := by
      rw [mem_sep dSstar]
      constructor
      · intro hAn
        exact ⟨mem_pow.mpr (codeSubset_sub cκ hn (liftFun_sub cκ eq hA)), n, hn, liftFun κ q A, hAn, rfl⟩
      · rintro ⟨_, m, hm, B, hBm, heq⟩
        obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq
        exact hBm
    have h3 := hqpres (codeSubset n A) hcAp
    rw [liftFun_codeSubset cκ eq hn hA] at h3
    exact hiff1.trans (h3.trans hiff2.symm)
  have hmv_ne : smallRowMoves κ (smallRecord κ) s ≠ ∅ :=
    neEmpty_of_mem (mem_smallRowMoves.mpr ⟨hcκ, q, mem_funcs.mpr eq.1, eq.smallRowGood cκ, hq_pass, cqc.2.1⟩)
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
    have hop1 := (ep.isV_opMem hMκ hMH htM hxM htxM).mp (htFun.op_mem.mpr ⟨hxV, rfl⟩)
    rw [hfixV x hxV, hfixV (app t x) htxV] at hop1
    have hrx_eq : app r x = app t x := (hrFun.op_mem.mp hop1).2.symm
    rw [hrx_eq]; exact htMoved
  -- 7. `r` fixes every seed `app b n` for `n ∈ omega V`.
  have hr_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have hbn := hb_in n hn
    rcases (hrGood.2.1 (app b n) hbn).2 with heq | hlt
    · exact heq.symm
    · apply False.elim
      apply htPass n hn
      rw [hs_app n hn, mem_trace, hp_moved]
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hbn, hlt⟩⟩
  -- 8. In particular `app r κ = κ`, so `r` fixes every `app s n`, hence `s`, hence `x` — contradiction!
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
  have hr_fix_x : app r x = x := hrResp s hs_list hr_s _ hop_row x hop_x hxκ
  exact hr_moves_x hr_fix_x

/-- Corollary: `P2Fixing κ` (fixing every `S ⊆ P(κ)` by some `q : V_{κ+2} ≺ V_{κ+2}` with
`crit(q) < κ` and `q(κ) = κ`) is refuted in pure `ZF` at every 1-extendible cardinal `κ`. -/
theorem no_1extendible_P2_fixing (κ : V) : ¬ (OneExtendible κ ∧ P2Fixing κ) := by
  rintro ⟨h1, hp2⟩
  obtain ⟨oκ, H, p, oH, ep, cp⟩ := h1
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  exact no_1extendible_TR2 κ ⟨⟨oκ, H, p, oH, ep, cp⟩, hp2.to_TR2Minus cκ⟩

/-! ### Explicit Non-Degeneracy Audit for `OneExtendible` and `TR2Minus` -/

theorem oneExtendible_nondegeneracy {κ : V} (h : OneExtendible κ) :
    ClosedRank κ ∧ Thin κ ∧ Cardinal κ ∧ omega V ∈ κ := by
  obtain ⟨oκ, H, p, oH, ep, cp⟩ := h
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  refine ⟨cκ, cκ.thin, ⟨oκ, fun a ha g hg => ?_⟩, cκ.omega_mem⟩
  exact cκ.no_surj_vRank a (ord_mem_vRank oκ ha) a (fun _ hz => hz) g hg

theorem TR2Minus_crit_cardinal {κ q c : V} (cκ : ClosedRank κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hc : c ∈ κ) :
    omega V ∈ c ∧ (∀ x, x ∈ c → succ x ∈ c) ∧ Cardinal c := by
  have hM := trans_vRank cκ.ord
  have hωM : omega V ∈ vRank κ := ord_mem_vRank cκ.ord cκ.omega_mem
  have hcM : c ∈ vRank κ := ord_mem_vRank cκ.ord hc
  have h1 := eq.crit_gt_omega hM hωM cqc hcM
  have h2 := eq.crit_is_limit hM hωM cqc hcM
  have h3 := eq.crit_is_cardinal hM cqc hcM fun a ha g hg => by
    have haM : a ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans hc ha)
    exact ((IsClosedV.inBase ⟨κ, cκ, rfl⟩ haM).fun_inBase (IsClosedV.inBase ⟨κ, cκ, rfl⟩ hcM) hg.1).mem
  exact ⟨h1, h2, h3⟩

end
end Bk
