import InternalDef

/-!
# Preservation of `Bk` structures under `Elementary (vRank ζ) j`

Using `MT` / `MP` over `M = vRank ζ` for `cζ : ClosedLimit ζ`, we prove that
every elementary self-embedding `j : vRank ζ ≺ vRank ζ` preserves basic set
operations, `ordAdd`, `Ord`, `Thin`, `KW`, `kRank`, `localRecord`, `row`,
`Action`, `ThinAction`, `LowerMap`, `Landing`, and `past`.
-/

set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

section BasicMT
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem hTrans_vRank : TransSet (vRank ζ) := trans_vRank cζ.ord

theorem MT.empty_mt : MT0 (vRank ζ) (∅ : V) := by
  intro Γ
  refine MT.unique (p := fun _ y => ∀ z, z ∈ vRank ζ → z ∉ y)
    (MP.all (p := fun (i : Γ.more.I) z => z ∉ i.2) (.neg (.mem .last MT.last.old))) ?_
  intro i _
  refine ⟨cζ.empty_mem, fun y hy => ?_⟩
  constructor
  · intro h; apply ext; intro z
    exact ⟨fun hz => (h z (trans_vRank cζ.ord y hy z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
  · rintro rfl z _ hz; exact not_mem_empty z hz

theorem MT.up_mt : MT2 (vRank ζ) (up (V := V)) := by
  intro Γ x y dx dy
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z = x i ∨ z = y i))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ z = x i.1 ∨ z = y i.1)
      (.iff (.mem .last MT.last.old) (.or (.eq .last dx.old.old) (.eq .last dy.old.old)))) ?_
  intro i hi
  have hx := dx.inM hi
  have hy := dy.inM hi
  refine ⟨cζ.up_mem hx hy, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_up]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro (rfl | rfl)
      · exact (h _ hx).mpr (.inl rfl)
      · exact (h _ hy).mpr (.inr rfl)
  · rintro rfl z _; exact mem_up

theorem MT.un_mt : MT1 (vRank ζ) (un (V := V)) := by
  intro Γ x dx
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ ∃ u, u ∈ x i ∧ z ∈ u))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ ∃ u, u ∈ x i.1 ∧ z ∈ u)
      (.iff (.mem .last MT.last.old)
        (MP.bex (trans_vRank cζ.ord) dx.old.old (.mem MT.last.old .last)))) ?_
  intro i hi
  have hx := dx.inM hi
  refine ⟨cζ.un_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_un]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨u, hu, hzu⟩
      exact (h z (trans_vRank cζ.ord u (trans_vRank cζ.ord _ hx u hu) z hzu)).mpr ⟨u, hu, hzu⟩
  · rintro rfl z _; exact mem_un

theorem MT.pow_mt : MT1 (vRank ζ) (pow (V := V)) := by
  intro Γ x dx
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z ⊆ x i))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ z ⊆ x i.1)
      (.iff (.mem .last MT.last.old) (MT.sub (trans_vRank cζ.ord) .last dx.old.old))) ?_
  intro i hi
  have hx := dx.inM hi
  refine ⟨cζ.pow_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_pow]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · intro hsub; exact (h z (cζ.sub_mem hx hsub)).mpr hsub
  · rintro rfl z _; exact mem_pow

theorem MT.op_mt : MT2 (vRank ζ) (op (V := V)) :=
  fun dx dy => MT.up_mt cζ (MT.up_mt cζ dx dx) (MT.up_mt cζ dx dy)

theorem MT.bin_mt : MT2 (vRank ζ) (bin (V := V)) :=
  fun dx dy => MT.un_mt cζ (MT.up_mt cζ dx dy)

theorem MT.succ_mt : MT1 (vRank ζ) (succ (V := V)) :=
  fun dx => MT.un_mt cζ (MT.up_mt cζ dx (MT.up_mt cζ dx dx))

theorem MT.cap_mt : MT2 (vRank ζ) (cap (V := V)) := by
  intro Γ x y dx dy
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z ∈ x i ∧ z ∈ y i))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ z ∈ x i.1 ∧ z ∈ y i.1)
      (.iff (.mem .last MT.last.old) (.and (.mem .last dx.old.old) (.mem .last dy.old.old)))) ?_
  intro i hi
  have hx := dx.inM hi
  refine ⟨cζ.cap_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_cap]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hzx, hzy⟩; exact (h z (trans_vRank cζ.ord _ hx z hzx)).mpr ⟨hzx, hzy⟩
  · rintro rfl z _; exact mem_cap

theorem MT.diff_mt : MT2 (vRank ζ) (diff (V := V)) := by
  intro Γ x y dx dy
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z ∈ x i ∧ z ∉ y i))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ z ∈ x i.1 ∧ z ∉ y i.1)
      (.iff (.mem .last MT.last.old) (.and (.mem .last dx.old.old) (.neg (.mem .last dy.old.old))))) ?_
  intro i hi
  have hx := dx.inM hi
  refine ⟨cζ.diff_mem hx, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_diff]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hzx, hzy⟩; exact (h z (trans_vRank cζ.ord _ hx z hzx)).mpr ⟨hzx, hzy⟩
  · rintro rfl z _; exact mem_diff

theorem MP.TransSet_mp : MP1 (vRank ζ) (TransSet (V := V)) := by
  intro Γ x dx
  exact MP.ball (trans_vRank cζ.ord) dx (MT.sub (trans_vRank cζ.ord) .last dx.old)

theorem MP.Ord_mp : MP1 (vRank ζ) (Ord (V := V)) := by
  intro Γ x dx
  exact .and (MP.TransSet_mp cζ dx) (MP.ball (trans_vRank cζ.ord) dx (MP.TransSet_mp cζ .last))

theorem MT.omega_mt : MT0 (vRank ζ) (omega V) := by
  intro Γ
  let Ind : V → Prop := fun a => (∅ : V) ∈ a ∧ ∀ n, n ∈ a → succ n ∈ a
  have dInd : MP1 (vRank ζ) Ind := fun da =>
    .and (.mem (MT.empty_mt cζ) da)
      (MP.ball (trans_vRank cζ.ord) da (.mem (MT.succ_mt cζ .last) da.old))
  refine MT.unique (p := fun _ w => Ind w ∧ ∀ a, a ∈ vRank ζ → Ind a → w ⊆ a)
    (.and (dInd .last) (MP.all (p := fun (i : Γ.more.I) a => Ind a → i.2 ⊆ a)
      (.imp (dInd .last) (MT.sub (trans_vRank cζ.ord) MT.last.old .last)))) ?_
  intro _ _
  refine ⟨cζ.omega_vRank, fun w hw => ?_⟩
  constructor
  · rintro ⟨hwI, hwmin⟩
    apply ext; intro z
    exact ⟨fun hz => hwmin (omega V) cζ.omega_vRank (omega_least V).1 z hz,
      fun hz => omega_subset hwI z hz⟩
  · rintro rfl
    exact ⟨(omega_least V).1, fun a _ ha => omega_subset ha⟩

theorem MT.app_mt : MT2 (vRank ζ) (app (V := V)) := by
  intro Γ g x dg dx
  let E : Γ.I → V → Prop := fun i y =>
    (op (x i) y ∈ g i ∧ ∀ w, w ∈ vRank ζ → op (x i) w ∈ g i → w = y) ∨
    (¬ (∃ u, u ∈ vRank ζ ∧ op (x i) u ∈ g i ∧ ∀ w, w ∈ vRank ζ → op (x i) w ∈ g i → w = u) ∧ y = ∅)
  have dUnique : MP (vRank ζ) Γ.more (fun i =>
      op (x i.1) i.2 ∈ g i.1 ∧ ∀ w, w ∈ vRank ζ → op (x i.1) w ∈ g i.1 → w = i.2) :=
    .and (.mem (MT.op_mt cζ dx.old .last) dg.old)
      (MP.all (p := fun (i : Γ.more.I) w => op (x i.1) w ∈ g i.1 → w = i.2)
        (.imp (.mem (MT.op_mt cζ dx.old.old .last) dg.old.old) (.eq .last MT.last.old)))
  have dEx : MP (vRank ζ) Γ (fun i =>
      ∃ u, u ∈ vRank ζ ∧ op (x i) u ∈ g i ∧ ∀ w, w ∈ vRank ζ → op (x i) w ∈ g i → w = u) :=
    MP.ex (p := fun i u => op (x i) u ∈ g i ∧ ∀ w, w ∈ vRank ζ → op (x i) w ∈ g i → w = u) dUnique
  have dE : MP (vRank ζ) Γ.more (fun i => E i.1 i.2) :=
    .or dUnique (.and dEx.old.neg (.eq .last (MT.empty_mt cζ)))
  refine MT.unique dE ?_
  intro i hi
  have hg := dg.inM hi
  have hmem_of_op : ∀ w, op (x i) w ∈ g i → w ∈ vRank ζ := fun w hw =>
    (op_parts (trans_vRank cζ.ord) (trans_vRank cζ.ord _ hg _ hw)).2
  by_cases hex : ∃ u, ∀ w, op (x i) w ∈ g i ↔ w = u
  · obtain ⟨u, hu⟩ := hex
    have hu_op : op (x i) u ∈ g i := (hu u).mpr rfl
    have huM : u ∈ vRank ζ := hmem_of_op u hu_op
    have happ : app (g i) (x i) = u := desc_eq hu_op (fun w hw => (hu w).mp hw)
    rw [happ]
    refine ⟨huM, fun y _ => ?_⟩
    constructor
    · rintro (⟨hyop, _⟩ | ⟨hne, _⟩)
      · exact (hu y).mp hyop
      · exact (hne ⟨u, huM, hu_op, fun w _ hw => (hu w).mp hw⟩).elim
    · rintro rfl
      exact .inl ⟨hu_op, fun w _ hw => (hu w).mp hw⟩
  · have happ : app (g i) (x i) = ∅ := by unfold app desc; rw [dif_neg hex]
    rw [happ]
    refine ⟨cζ.empty_mem, fun y _ => ?_⟩
    constructor
    · rintro (⟨hyop, hyuniq⟩ | ⟨_, rfl⟩)
      · exfalso; apply hex; refine ⟨y, fun w => ⟨fun hw => hyuniq w (hmem_of_op w hw) hw,
          fun e => e.symm ▸ hyop⟩⟩
      · rfl
    · rintro rfl
      refine .inr ⟨?_, rfl⟩
      rintro ⟨u, _, huop, huuniq⟩
      apply hex
      exact ⟨u, fun w => ⟨fun hw => huuniq w (hmem_of_op w hw) hw, fun e => e.symm ▸ huop⟩⟩

theorem MP.IsFun_mp : MP3 (vRank ζ) (IsFun (V := V)) := by
  intro Γ g a b dg da db
  have dP : MP (vRank ζ) Γ (fun i =>
      (∀ z, z ∈ g i → ∃ x, x ∈ a i ∧ z = op x (app (g i) x)) ∧
      (∀ x, x ∈ a i → op x (app (g i) x) ∈ g i) ∧
      (∀ x, x ∈ a i → app (g i) x ∈ b i)) :=
    .and
      (MP.ball (trans_vRank cζ.ord) dg
        (MP.bex (trans_vRank cζ.ord) da.old
          (.eq MT.last.old (MT.op_mt cζ .last (MT.app_mt cζ dg.old.old .last)))))
      (.and
        (MP.ball (trans_vRank cζ.ord) da
          (.mem (MT.op_mt cζ .last (MT.app_mt cζ dg.old .last)) dg.old))
        (MP.ball (trans_vRank cζ.ord) da
          (.mem (MT.app_mt cζ dg.old .last) db.old)))
  refine MP.congr dP (fun _ _ => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    apply ext; intro z; rw [mem_graph (by definable)]
    exact ⟨h1 z, fun ⟨x, hx, e⟩ => e ▸ h2 x hx⟩
  · intro hf
    refine ⟨fun z hz => hf.mem.mp hz, fun x hx => hf.op_mem.mpr ⟨hx, rfl⟩, hf.2⟩

theorem MT.funcs_mt : MT2 (vRank ζ) (funcs (V := V)) := by
  intro Γ a b da db
  refine MT.unique (p := fun i w => ∀ f, f ∈ vRank ζ → (f ∈ w ↔ IsFun f (a i) (b i)))
    (MP.all (p := fun (i : Γ.more.I) f => f ∈ i.2 ↔ IsFun f (a i.1) (b i.1))
      (.iff (.mem .last MT.last.old) (MP.IsFun_mp cζ .last da.old.old db.old.old))) ?_
  intro i hi
  have ha := da.inM hi
  have hb := db.inM hi
  refine ⟨cζ.funcs_mem ha hb, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro f; rw [mem_funcs]
    constructor
    · intro hf; exact (h f (trans_vRank cζ.ord w hw f hf)).mp hf
    · intro hf
      have hfM : f ∈ vRank ζ := trans_vRank cζ.ord _ (cζ.funcs_mem ha hb) f (mem_funcs.mpr hf)
      exact (h f hfM).mpr hf
  · rintro rfl f _; exact mem_funcs

theorem MT.sep_mt {Γ : Ctx V} {a : Γ.I → V} {p : Γ.I → V → Prop}
    (da : MT (vRank ζ) Γ a) (dp : MP (vRank ζ) Γ.more (fun i => p i.1 i.2))
    (hp_d1 : ∀ i, D₁ (p i)) :
    MT (vRank ζ) Γ (fun i => sep (a i) (p i)) := by
  refine MT.unique (p := fun i w => ∀ z, z ∈ vRank ζ → (z ∈ w ↔ z ∈ a i ∧ p i z))
    (MP.all (p := fun (i : Γ.more.I) z => z ∈ i.2 ↔ z ∈ a i.1 ∧ p i.1 z)
      (.iff (.mem .last MT.last.old) (.and (.mem .last da.old.old)
        (dp.move (Δ := Γ.more.more) (f := fun j => (j.1.1, j.2))
          (by rintro _ (rfl | ⟨u, hu, rfl⟩)
              · exact .inl rfl
              · exact .inr ⟨_, .inr ⟨u, hu, rfl⟩, rfl⟩))))) ?_
  intro i hi
  have ha := da.inM hi
  refine ⟨cζ.sep_mem (hp_d1 i) ha, fun w hw => ?_⟩
  constructor
  · intro h; apply ext; intro z; rw [mem_sep (hp_d1 i)]
    constructor
    · intro hz; exact (h z (trans_vRank cζ.ord w hw z hz)).mp hz
    · rintro ⟨hza, hpz⟩; exact (h z (trans_vRank cζ.ord _ ha z hza)).mpr ⟨hza, hpz⟩
  · rintro rfl z _; exact mem_sep (hp_d1 i)

theorem MP.Onto_mp : MP3 (vRank ζ) (Onto (V := V)) := by
  intro Γ g s h dg ds dh
  exact .and (MP.IsFun_mp cζ dg ds dh)
    (MP.ball (trans_vRank cζ.ord) dh
      (MP.bex (trans_vRank cζ.ord) ds.old (.eq (MT.app_mt cζ dg.old.old .last) MT.last.old)))

theorem MP.Thin_mp : MP1 (vRank ζ) (Thin (V := V)) := by
  intro Γ h dh
  have dP : MP (vRank ζ) Γ (fun i =>
      ∀ a, a ∈ h i → ∀ s, s ∈ pow (pow (pow a)) → ∀ g, g ∈ funcs s (h i) → ¬ Onto g s (h i)) :=
    MP.ball (trans_vRank cζ.ord) dh
      (MP.ball (trans_vRank cζ.ord) (MT.pow_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ .last)))
        (MP.ball (trans_vRank cζ.ord) (MT.funcs_mt cζ .last dh.old.old)
          (.neg (MP.Onto_mp cζ .last MT.last.old dh.old.old.old))))
  refine MP.congr dP (fun _ _ => ?_)
  constructor
  · intro hthin a ha s hs g hg
    exact hthin a ha s (mem_pow.mpr hs) g (mem_funcs.mpr hg.1) hg
  · intro hthin a ha s hs g _ hg
    exact hthin a ha s (mem_pow.mp hs) g hg

theorem MT.less_mt : MT3 (vRank ζ) (less (V := V)) := by
  intro Γ a f g da df dg
  exact MT.sep_mt cζ da (.mem (MT.app_mt cζ df.old .last) (MT.app_mt cζ dg.old .last))
    (fun _ => by definable)

theorem MT.movedSet_mt : MT2 (vRank ζ) (movedSet (V := V)) := by
  intro Γ p h dp dh
  exact MT.sep_mt cζ dh (.mem .last (MT.app_mt cζ dp.old .last)) (fun _ => by definable)

theorem MP.Ultra_mp : MP2 (vRank ζ) (Ultra (V := V)) := by
  intro Γ a D da dD
  have dP : MP (vRank ζ) Γ (fun i =>
      D i ⊆ pow (a i) ∧ a i ∈ D i ∧
      (∀ A, A ∈ pow (a i) → ∀ B, B ∈ pow (a i) → (cap A B ∈ D i ↔ A ∈ D i ∧ B ∈ D i)) ∧
      (∀ A, A ∈ pow (a i) → (diff (a i) A ∈ D i ↔ A ∉ D i))) :=
    .and (MT.sub (trans_vRank cζ.ord) dD (MT.pow_mt cζ da))
      (.and (.mem da dD)
        (.and
          (MP.ball (trans_vRank cζ.ord) (MT.pow_mt cζ da)
            (MP.ball (trans_vRank cζ.ord) (MT.pow_mt cζ da.old)
              (.iff (.mem (MT.cap_mt cζ MT.last.old .last) dD.old.old)
                (.and (.mem MT.last.old dD.old.old) (.mem .last dD.old.old)))))
          (MP.ball (trans_vRank cζ.ord) (MT.pow_mt cζ da)
            (.iff (.mem (MT.diff_mt cζ da.old .last) dD.old) (.neg (.mem .last dD.old))))))
  refine MP.congr dP (fun _ _ => ?_)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun A B hA hB => h3 A (mem_pow.mpr hA) B (mem_pow.mpr hB),
      fun A hA => h4 A (mem_pow.mpr hA)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun A hA B hB => h3 A B (mem_pow.mp hA) (mem_pow.mp hB),
      fun A hA => h4 A (mem_pow.mp hA)⟩

theorem MP.WFOn_mp {Γ : Ctx V} {a : Γ.I → V} {R : Γ.I → V → V → Prop}
    (da : MT (vRank ζ) Γ a)
    (dR : MP (vRank ζ) Γ.more.more (fun i => R i.1.1 i.1.2 i.2)) :
    MP (vRank ζ) Γ (fun i => WFOn (a i) (R i)) := by
  have dP : MP (vRank ζ) Γ (fun i =>
      ∀ s, s ∈ pow (a i) → s ≠ ∅ → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → ¬ R i y x) :=
    MP.ball (trans_vRank cζ.ord) (MT.pow_mt cζ da)
      (.imp (MT.ne .last (MT.empty_mt cζ))
        (MP.bex (trans_vRank cζ.ord) .last
          (MP.ball (trans_vRank cζ.ord) MT.last.old
            (.neg (dR.move (Δ := Γ.more.more.more) (f := fun j => ((j.1.1.1, j.2), j.1.2))
              (by rintro _ (rfl | ⟨u, hu, rfl⟩)
                  · exact .inr ⟨Prod.snd, .inl rfl, rfl⟩
                  · rcases hu with rfl | ⟨w, hw, rfl⟩
                    · exact .inl rfl
                    · exact .inr ⟨_, .inr ⟨_, .inr ⟨w, hw, rfl⟩, rfl⟩, rfl⟩))))))
  refine MP.congr dP (fun _ _ => ?_)
  constructor
  · intro h s hs hne; exact h s (mem_pow.mpr hs) hne
  · intro h s hs hne; exact h s (mem_pow.mp hs) hne

/-- General characterization of `recGraph a R F` inside `vRank ζ` when `WFOn a R`,
`PredLocal a R F`, and `recGraph a R F ∈ vRank ζ`. -/
def IsRecGraph (M a : V) (F : V → V → V) (g : V) : Prop :=
  (∀ z, z ∈ g → ∃ x, x ∈ a ∧ ∃ y, y ∈ M ∧ z = op x y) ∧
  (∀ x, x ∈ a → ∃ y, y ∈ M ∧ op x y ∈ g ∧ (∀ w, w ∈ M → op x w ∈ g → w = y) ∧ y = F x g)

theorem isRecGraph_iff_eq {a g : V} {R : V → V → Prop} {F : V → V → V}
    (dR : D₂ R) (dF : T₂ F) (wf : WFOn a R) (loc : PredLocal a R F)
    (hrecM : recGraph a R F ∈ vRank ζ) (hgM : g ∈ vRank ζ) :
    IsRecGraph (vRank ζ) a F g ↔ g = recGraph a R F := by
  have hM := trans_vRank cζ.ord
  have hrec_graph : ∀ z, z ∈ recGraph a R F ↔ ∃ x, x ∈ a ∧ z = op x (app (recGraph a R F) x) := by
    intro z; unfold recGraph
    have drv := @defRecVal V _ R F a dR dF
    rw [mem_graph drv]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
  have hrec_op : ∀ x y, op x y ∈ recGraph a R F ↔ x ∈ a ∧ y = app (recGraph a R F) x := by
    intro x y; rw [hrec_graph]
    constructor
    · rintro ⟨u, hu, he⟩; obtain ⟨rfl, rfl⟩ := op_inj he; exact ⟨hu, rfl⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩
  constructor
  · rintro ⟨hdom, hstep⟩
    have hval : ∀ x, x ∈ a → ∀ y, op x y ∈ g ↔ y = app (recGraph a R F) x := by
      apply wf.induction (fun x => ∀ y, op x y ∈ g ↔ y = app (recGraph a R F) x) (by definable)
      intro x hx ih
      obtain ⟨y0, _, hy0op, hy0uniq, hy0eq⟩ := hstep x hx
      have hFeq : F x g = F x (recGraph a R F) := by
        apply loc x hx
        intro u hu hux w
        rw [ih u hu hux w, hrec_op u w]
        exact ⟨fun e => ⟨hu, e⟩, And.right⟩
      have hy0_rec : y0 = app (recGraph a R F) x := by
        rw [hy0eq, hFeq, ← wf.rec_eq dR dF loc hx]
      intro y
      constructor
      · intro hop
        have hyM : y ∈ vRank ζ := (op_parts hM (hM g hgM _ hop)).2
        exact (hy0uniq y hyM hop).trans hy0_rec
      · rintro rfl; exact hy0_rec ▸ hy0op
    apply ext; intro z
    rw [hrec_graph]
    constructor
    · intro hz
      obtain ⟨x, hx, y, _, rfl⟩ := hdom z hz
      exact ⟨x, hx, congrArg (op x) ((hval x hx y).mp hz)⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hval x hx _).mpr rfl
  · rintro rfl
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hrec_graph z).mp hz
      exact ⟨x, hx, _, (op_parts hM (hM _ hrecM _ hz)).2, rfl⟩
    · have hop : op x (app (recGraph a R F) x) ∈ recGraph a R F := (hrec_op x _).mpr ⟨hx, rfl⟩
      exact ⟨app (recGraph a R F) x, (op_parts hM (hM _ hrecM _ hop)).2, hop,
        fun w _ hw => ((hrec_op x w).mp hw).2, wf.rec_eq dR dF loc hx⟩

theorem MT.isRecGraph_mp {Γ : Ctx V} {a g : Γ.I → V}
    {F : Γ.I → V → V → V}
    (da : MT (vRank ζ) Γ a) (dg : MT (vRank ζ) Γ g)
    (dF : MT (vRank ζ) Γ.more (fun i => F i.1 i.2 (g i.1))) :
    MP (vRank ζ) Γ (fun i => IsRecGraph (vRank ζ) (a i) (F i) (g i)) := by
  have hM := trans_vRank cζ.ord
  refine .and
    (MP.ball hM dg (MP.bex hM da.old (MP.ex (p := fun (j : Γ.more.more.I) y => j.1.2 = op j.2 y)
      (.eq MT.last.old.old (MT.op_mt cζ MT.last.old .last)))))
    (MP.ball hM da (MP.ex (p := fun (j : Γ.more.I) y =>
        op j.2 y ∈ g j.1 ∧
        (∀ w, w ∈ vRank ζ → op j.2 w ∈ g j.1 → w = y) ∧
        y = F j.1 j.2 (g j.1))
      (.and (.mem (MT.op_mt cζ MT.last.old .last) dg.old.old)
        (.and
          (MP.all (p := fun (j : Γ.more.more.I) w => op j.1.2 w ∈ g j.1.1 → w = j.2)
            (.imp (.mem (MT.op_mt cζ MT.last.old.old .last) dg.old.old.old)
              (.eq .last MT.last.old)))
          (.eq .last dF.old)))))

end BasicMT

end
end Bk
