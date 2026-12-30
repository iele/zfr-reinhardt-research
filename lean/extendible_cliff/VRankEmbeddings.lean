import DownwardBarrierCore

/-!
# Cumulative Hierarchy `vRank`, Two-Model Elementarity `ElemEmb`, Uniform Definability `UT`/`UP`,
# and `OneExtendible` Closure Laws

Clean, self-contained infrastructure for Team 8-A's proof of the exact `V_{κ+1}` vs `V_{κ+2}`
cliff (`no_1extendible_TR2` and `no_1extendible_P2_fixing`) in pure `ZF`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Cumulative Hierarchy `vRank` -/

def vStep (α G : V) : V :=
  un (repl α (fun β => pow (app G β)))

theorem vStep_df : T₂ (vStep (V := V)) := by
  unfold vStep
  definable

theorem vStep_local {θ : V} (oθ : Ord θ) :
    PredLocal θ (fun x y => x ∈ y) vStep := by
  intro α hα u v heq
  unfold vStep
  have hrepl : repl α (fun β => pow (app u β)) = repl α (fun β => pow (app v β)) := by
    apply ext; intro z
    rw [mem_repl (show T₁ (fun β => pow (app u β)) by definable),
        mem_repl (show T₁ (fun β => pow (app v β)) by definable)]
    have he : ∀ β, β ∈ α → app u β = app v β :=
      fun β hβ => app_eq_on (heq β (oθ.mem_trans hα hβ) hβ)
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ))⟩,
           fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ)).symm⟩⟩
  rw [hrepl]

def vTable (θ : V) : V :=
  recGraph θ (fun x y => x ∈ y) vStep

def vRank (α : V) : V :=
  app (vTable (succ α)) α

theorem vTable_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => vTable (u i)) := by
  unfold vTable
  definable

theorem vRank_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => vRank (u i)) := by
  unfold vRank
  definable

theorem vTable_eq {θ α : V} (oθ : Ord θ) (hα : α ∈ θ) :
    app (vTable θ) α = vStep α (vTable θ) :=
  (mem_wfOn θ).rec_eq (by definable) vStep_df (vStep_local oθ) hα

theorem vTable_agree {θ₁ θ₂ α : V} (o1 : Ord θ₁) (o2 : Ord θ₂)
    (h1 : α ∈ θ₁) (h2 : α ∈ θ₂) :
    app (vTable θ₁) α = app (vTable θ₂) α := by
  refine o1.induction
    (fun u => u ∈ θ₂ → app (vTable θ₁) u = app (vTable θ₂) u)
    (by definable) ?_ α h1 h2
  intro u hu1 ih hu2
  rw [vTable_eq o1 hu1, vTable_eq o2 hu2]
  unfold vStep
  have hrepl : repl u (fun β => pow (app (vTable θ₁) β)) =
      repl u (fun β => pow (app (vTable θ₂) β)) := by
    apply ext; intro z
    rw [mem_repl (show T₁ (fun β => pow (app (vTable θ₁) β)) by definable),
        mem_repl (show T₁ (fun β => pow (app (vTable θ₂) β)) by definable)]
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (ih β hβ (o2.mem_trans hu2 hβ)))⟩,
           fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (ih β hβ (o2.mem_trans hu2 hβ))).symm⟩⟩
  rw [hrepl]

theorem vRank_eq {α : V} (oα : Ord α) :
    vRank α = un (repl α (fun β => pow (vRank β))) := by
  rw [vRank, vTable_eq oα.succ (self_mem_succ α), vStep]
  have hrepl : repl α (fun β => pow (app (vTable (succ α)) β)) =
      repl α (fun β => pow (vRank β)) := by
    apply ext; intro z
    rw [mem_repl (show T₁ (fun β => pow (app (vTable (succ α)) β)) by definable),
        mem_repl (show T₁ (fun β => pow (vRank β)) by definable)]
    have he : ∀ β, β ∈ α → app (vTable (succ α)) β = vRank β := fun β hβ =>
      vTable_agree oα.succ (oα.mem hβ).succ (mem_succ.mpr (.inl hβ)) (self_mem_succ β)
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ))⟩,
           fun ⟨β, hβ, h⟩ => ⟨β, hβ, h.trans (congrArg pow (he β hβ)).symm⟩⟩
  rw [hrepl]

theorem mem_vRank_iff {α x : V} (oα : Ord α) :
    x ∈ vRank α ↔ ∃ β, β ∈ α ∧ x ⊆ vRank β := by
  rw [vRank_eq oα, mem_un]
  have d : T₁ (fun β : V => pow (vRank β)) := by definable
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_repl d).mp hy
    exact ⟨β, hβ, mem_pow.mp hxy⟩
  · rintro ⟨β, hβ, hsub⟩
    exact ⟨pow (vRank β), (mem_repl d).mpr ⟨β, hβ, rfl⟩, mem_pow.mpr hsub⟩

theorem vRank_mono_mem {α β : V} (oα : Ord α) (hβα : β ∈ α) : vRank β ⊆ vRank α := by
  intro x hx
  obtain ⟨γ, hγβ, hsub⟩ := (mem_vRank_iff (oα.mem hβα)).mp hx
  exact (mem_vRank_iff oα).mpr ⟨γ, oα.mem_trans hβα hγβ, hsub⟩

theorem vRank_mono_sub {α β : V} (oα : Ord α) (oβ : Ord β) (hsub : α ⊆ β) :
    vRank α ⊆ vRank β := by
  rcases (oα.subset_iff oβ).mp hsub with h | rfl
  · exact vRank_mono_mem oβ h
  · exact fun _ h => h

theorem trans_vRank {α : V} (oα : Ord α) : TransSet (vRank α) := by
  refine oα.succ.induction (fun γ => TransSet (vRank γ)) (by definable) ?_ α (self_mem_succ α)
  intro γ hγ ih x hx y hy
  have oγ := oα.succ.mem hγ
  obtain ⟨β, hβγ, hsub⟩ := (mem_vRank_iff oγ).mp hx
  exact vRank_mono_mem oγ hβγ y (hsub y hy)

theorem vRank_succ {α : V} (oα : Ord α) : vRank (succ α) = pow (vRank α) := by
  apply ext; intro x
  rw [mem_vRank_iff oα.succ, mem_pow]
  constructor
  · rintro ⟨β, hβ, hsub⟩
    rcases mem_succ.mp hβ with hβα | rfl
    · exact fun z hz => vRank_mono_mem oα hβα z (hsub z hz)
    · exact hsub
  · intro hsub
    exact ⟨α, self_mem_succ α, hsub⟩

theorem ord_sub_vRank {α : V} (oα : Ord α) : α ⊆ vRank α := by
  refine oα.succ.induction (fun γ => γ ⊆ vRank γ) (by definable) ?_ α (self_mem_succ α)
  intro γ hγ ih β hβγ
  have oγ := oα.succ.mem hγ
  exact (mem_vRank_iff oγ).mpr ⟨β, hβγ, ih β hβγ⟩

theorem ord_mem_vRank {α β : V} (oα : Ord α) (hβα : β ∈ α) : β ∈ vRank α :=
  ord_sub_vRank oα β hβα

theorem ord_of_mem_vRank {α β : V} (oα : Ord α) (oβ : Ord β) (hmem : β ∈ vRank α) : β ∈ α := by
  refine oα.succ.induction (fun γ => ∀ δ, Ord δ → δ ∈ vRank γ → δ ∈ γ) (by definable)
    ?_ α (self_mem_succ α) β oβ hmem
  intro γ hγ ih δ oδ hδ
  have oγ := oα.succ.mem hγ
  obtain ⟨η, hηγ, hsub⟩ := (mem_vRank_iff oγ).mp hδ
  have hsubη : δ ⊆ η := fun z hz => ih η hηγ z (oδ.mem hz) (hsub z hz)
  exact oγ.subset_mem oδ hηγ hsubη

theorem mem_vRank_succ_iff {α x : V} (oα : Ord α) : x ∈ vRank (succ α) ↔ x ⊆ vRank α := by
  rw [vRank_succ oα, mem_pow]

theorem vRank_mem_vRank_succ {α : V} (oα : Ord α) : vRank α ∈ vRank (succ α) :=
  (mem_vRank_succ_iff oα).mpr (fun _ h => h)

theorem vRank_mem_vRank {α β : V} (oα : Ord α) (hβα : β ∈ α) : vRank β ∈ vRank α :=
  (mem_vRank_iff oα).mpr ⟨β, hβα, fun _ h => h⟩

theorem mem_vRank_of_limit_iff {κ x : V} (oκ : Ord κ)
    (hx : x ∈ vRank (succ κ)) :
    x ∈ vRank κ ↔ ∃ y, y ∈ vRank (succ κ) ∧ x ∈ y := by
  constructor
  · intro hxκ
    refine ⟨up x x, (mem_vRank_succ_iff oκ).mpr ?_, mem_up.mpr (.inl rfl)⟩
    intro z hz
    rcases mem_up.mp hz with rfl | rfl <;> exact hxκ
  · rintro ⟨y, hy, hxy⟩
    exact ((mem_vRank_succ_iff oκ).mp hy) x hxy

/-- Limit rank segments are closed under `∅, up, op, un, bin, succ, cap, diff, pow, funcs`. -/
theorem vRank_limit_closed {κ : V} (oκ : Ord κ) (hω : omega V ∈ κ)
    (hlim : ∀ α, α ∈ κ → succ α ∈ κ) :
    (∅ : V) ∈ vRank κ ∧
    (∀ {x y}, x ∈ vRank κ → y ∈ vRank κ → up x y ∈ vRank κ) ∧
    (∀ {x}, x ∈ vRank κ → un x ∈ vRank κ) ∧
    (∀ {x}, x ∈ vRank κ → pow x ∈ vRank κ) ∧
    (∀ {x y}, x ∈ vRank κ → y ⊆ x → y ∈ vRank κ) := by
  have h0 : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans hω empty_mem_omega)
  have hup : ∀ {x y}, x ∈ vRank κ → y ∈ vRank κ → up x y ∈ vRank κ := by
    intro x y hx hy
    obtain ⟨α, hα, hxa⟩ := (mem_vRank_iff oκ).mp hx
    obtain ⟨β, hβ, hyb⟩ := (mem_vRank_iff oκ).mp hy
    let γ := bin α β
    have hγ : γ ∈ κ := by
      dsimp only [γ]
      rcases (oκ.mem hα).trichotomy (oκ.mem hβ) with h | rfl | h
      · have heq : bin α β = β := ext fun z => by
          rw [mem_bin]
          exact ⟨fun hz => hz.elim (fun hza => (oκ.mem hβ).mem_trans h hza) id, Or.inr⟩
        rw [heq]; exact hβ
      · have heq : bin α α = α := ext fun z => by rw [mem_bin, or_self]
        rw [heq]; exact hα
      · have heq : bin α β = α := ext fun z => by
          rw [mem_bin]
          exact ⟨fun hz => hz.elim id (fun hzb => (oκ.mem hα).mem_trans h hzb), Or.inl⟩
        rw [heq]; exact hα
    have hαγ : α ⊆ γ := fun _ hz => mem_bin.mpr (.inl hz)
    have hβγ : β ⊆ γ := fun _ hz => mem_bin.mpr (.inr hz)
    have hxγ : x ∈ vRank (succ γ) :=
      (mem_vRank_succ_iff (oκ.mem hγ)).mpr (fun z hz => vRank_mono_sub (oκ.mem hα) (oκ.mem hγ) hαγ z (hxa z hz))
    have hyγ : y ∈ vRank (succ γ) :=
      (mem_vRank_succ_iff (oκ.mem hγ)).mpr (fun z hz => vRank_mono_sub (oκ.mem hβ) (oκ.mem hγ) hβγ z (hyb z hz))
    exact (mem_vRank_iff oκ).mpr ⟨succ γ, hlim γ hγ, fun z hz => by
      rcases mem_up.mp hz with rfl | rfl <;> assumption⟩
  have hsub : ∀ {x y}, x ∈ vRank κ → y ⊆ x → y ∈ vRank κ := by
    intro x y hx hyx
    obtain ⟨α, hα, hxa⟩ := (mem_vRank_iff oκ).mp hx
    exact (mem_vRank_iff oκ).mpr ⟨α, hα, fun z hz => hxa z (hyx z hz)⟩
  have hun : ∀ {x}, x ∈ vRank κ → un x ∈ vRank κ := by
    intro x hx
    obtain ⟨α, hα, hxa⟩ := (mem_vRank_iff oκ).mp hx
    refine (mem_vRank_iff oκ).mpr ⟨α, hα, fun z hz => ?_⟩
    obtain ⟨w, hwx, hzw⟩ := mem_un.mp hz
    exact trans_vRank (oκ.mem hα) w (hxa w hwx) z hzw
  have hpow : ∀ {x}, x ∈ vRank κ → pow x ∈ vRank κ := by
    intro x hx
    obtain ⟨α, hα, hxa⟩ := (mem_vRank_iff oκ).mp hx
    refine (mem_vRank_iff oκ).mpr ⟨succ α, hlim α hα, fun z hz => ?_⟩
    exact (mem_vRank_succ_iff (oκ.mem hα)).mpr (fun w hw => hxa w ((mem_pow.mp hz) w hw))
  exact ⟨h0, hup, hun, hpow, hsub⟩

theorem vRank_limit_op {κ x y : V} (oκ : Ord κ) (hω : omega V ∈ κ)
    (hlim : ∀ α, α ∈ κ → succ α ∈ κ) (hx : x ∈ vRank κ) (hy : y ∈ vRank κ) :
    op x y ∈ vRank κ := by
  have h := vRank_limit_closed oκ hω hlim
  exact h.2.1 (h.2.1 hx hx) (h.2.1 hx hy)

theorem vRank_limit_bin {κ x y : V} (oκ : Ord κ) (hω : omega V ∈ κ)
    (hlim : ∀ α, α ∈ κ → succ α ∈ κ) (hx : x ∈ vRank κ) (hy : y ∈ vRank κ) :
    bin x y ∈ vRank κ := by
  have h := vRank_limit_closed oκ hω hlim
  exact h.2.2.1 (h.2.1 hx hy)

theorem vRank_limit_funcs {κ a b : V} (oκ : Ord κ) (hω : omega V ∈ κ)
    (hlim : ∀ α, α ∈ κ → succ α ∈ κ) (ha : a ∈ vRank κ) (hb : b ∈ vRank κ) :
    funcs a b ∈ vRank κ := by
  have h := vRank_limit_closed oκ hω hlim
  have h3 : pow (pow (pow (bin a b))) ∈ vRank κ :=
    h.2.2.2.1 (h.2.2.2.1 (h.2.2.2.1 (vRank_limit_bin oκ hω hlim ha hb)))
  exact h.2.2.2.2 h3 (fun _ hz => ((mem_sep (by definable)).mp hz).1)

theorem vRank_limit_vTable {κ α : V} (oκ : Ord κ) (hω : omega V ∈ κ)
    (hlim : ∀ γ, γ ∈ κ → succ γ ∈ κ) (hα : α ∈ κ) :
    vTable (succ α) ∈ vRank κ := by
  have h := vRank_limit_closed oκ hω hlim
  have hsα : succ α ∈ κ := hlim α hα
  have hsub : vTable (succ α) ⊆ pow (pow (vRank (succ (succ α)))) := by
    intro z hz
    have dt : T₁ (recVal (succ α) (fun x y => x ∈ y) vStep) :=
      defRecVal _ (by definable) vStep_df
    obtain ⟨β, hβ, rfl⟩ := (mem_graph dt).mp hz
    have hβ_eq : recVal (succ α) (fun x y => x ∈ y) vStep β = vRank β := by
      rw [← app_recGraph (by definable) vStep_df hβ]
      exact vTable_agree (oκ.mem hsα) (oκ.mem (oκ.mem_trans hsα hβ)).succ hβ (self_mem_succ β)
    rw [hβ_eq]
    have hβ_in : β ∈ vRank (succ (succ α)) :=
      ord_mem_vRank (oκ.mem hsα).succ (mem_succ.mpr (.inl hβ))
    have hvβ_in : vRank β ∈ vRank (succ (succ α)) :=
      vRank_mem_vRank (oκ.mem hsα).succ (mem_succ.mpr (.inl hβ))
    exact op_mem_pow hβ_in hvβ_in
  have hvss : vRank (succ (succ α)) ∈ vRank κ :=
    vRank_mem_vRank oκ (hlim _ hsα)
  exact h.2.2.2.2 (h.2.2.2.1 (h.2.2.2.1 hvss)) hsub

/-! ## Section 2: Two-Model Elementary Embeddings `ElemEmb` & Uniform Definability `UT` / `UP` -/

/-- Elementary embedding between two set structures `(M, ∈)` and `(N, ∈)`. -/
def ElemEmb (M N p : V) : Prop :=
  IsFun p M N ∧ ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
    (φ.sat M v ↔ φ.sat N (fun i => app p (v i)))

theorem Elementary.toElemEmb {M j : V} (ej : Elementary M j) : ElemEmb M M j := ej

theorem ElemEmb.preserves {M N p x y : V} (ep : ElemEmb M N p)
    (hx : x ∈ M) (hy : y ∈ M) : x ∈ y ↔ app p x ∈ app p y :=
  ep.2 (.mem true false) (env2 x y) (env2_in hx hy)

theorem ElemEmb.injective {M N p x y : V} (ep : ElemEmb M N p)
    (hx : x ∈ M) (hy : y ∈ M) : x = y ↔ app p x = app p y :=
  ep.2 (.eq true false) (env2 x y) (env2_in hx hy)

theorem ElemEmb.sub_iff {M N p x y : V} (hM : TransSet M) (hN : TransSet N)
    (ep : ElemEmb M N p) (hx : x ∈ M) (hy : y ∈ M) :
    x ⊆ y ↔ app p x ⊆ app p y := by
  have h1 := ep.2 (subSatF true false) (env2 x y) (env2_in hx hy)
  rw [subSatF_spec hM (x := true) (y := false) (v := env2 x y) hx] at h1
  have hfun : (fun i => app p (env2 x y i)) = env2 (app p x) (app p y) := by
    funext i; cases i <;> rfl
  rw [hfun, subSatF_spec hN (x := true) (y := false) (v := env2 (app p x) (app p y)) (ep.1.app hx)] at h1
  exact h1

theorem ElemEmb.ord_iff {M N p x : V} (hM : TransSet M) (hN : TransSet N)
    (ep : ElemEmb M N p) (hx : x ∈ M) :
    Ord x ↔ Ord (app p x) := by
  have h1 := ep.2 (ordSatF ()) (fun _ => x) (fun _ => hx)
  rw [ordSatF_spec hM (x := ()) (v := fun _ => x) hx,
    ordSatF_spec hN (x := ()) (v := fun _ => app p x) (ep.1.app hx)] at h1
  exact h1

theorem ElemEmb.up_map {M N p x y : V} (hM : TransSet M) (hN : TransSet N)
    (ep : ElemEmb M N p) (hxy : up x y ∈ M) :
    app p (up x y) = up (app p x) (app p y) := by
  obtain ⟨hx, hy⟩ := up_parts hM hxy
  let v := extendEnv (env2 x y) (up x y)
  have hv : ∀ i, v i ∈ M := fun i => match i with
    | none => hxy
    | some b => env2_in hx hy b
  have img := (pairSentence_spec _).mp ((ep.2 pairSentence v hv).mp
    ((pairSentence_spec _).mpr fun _ _ => mem_up))
  apply ext; intro z; rw [mem_up]
  by_cases hz : z ∈ N
  · exact img z hz
  · constructor
    · exact fun hz' => (hz (hN _ (ep.1.app hxy) z hz')).elim
    · rintro (rfl | rfl)
      · exact (hz (ep.1.app hx)).elim
      · exact (hz (ep.1.app hy)).elim

theorem ElemEmb.op_map {M N p x y : V} (hM : TransSet M) (hN : TransSet N)
    (ep : ElemEmb M N p) (hxy : op x y ∈ M) :
    app p (op x y) = op (app p x) (app p y) := by
  have hu := up_parts hM hxy
  exact (ep.up_map hM hN hxy).trans (by rw [ep.up_map hM hN hu.1, ep.up_map hM hN hu.2]; rfl)

/-- Functorial variable renaming on `Bk.Formula`. -/
def Formula.mapVar {α β : Type} (f : α → β) : Formula α → Formula β
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .neg a => .neg (a.mapVar f)
  | .and a b => .and (a.mapVar f) (b.mapVar f)
  | .all a => .all (a.mapVar (Option.map f))

theorem Formula.sat_mapVar {M : V} {α β : Type} (f : α → β) (φ : Formula α) (v : β → V) :
    (φ.mapVar f).sat M v ↔ φ.sat M (fun i => v (f i)) := by
  induction φ generalizing β with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | neg a ih => exact not_congr (ih f v)
  | and a b iha ihb => exact and_congr (iha f v) (ihb f v)
  | all a ih =>
    simp only [mapVar, Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have h1 := ih (Option.map f) (extendEnv v x)
    have hfun : (fun i => extendEnv v x (Option.map f i)) = extendEnv (fun i => v (f i)) x := by
      funext o; cases o <;> rfl
    rw [hfun] at h1
    exact h1

/-- Membership of all context variables in `M`. -/
def InM (M : V) {Γ : Ctx V} (i : Γ.I) : Prop :=
  ∀ x, Γ.var x → x i ∈ M

theorem InM.nil (M : V) (i : (Ctx.nil V).I) : InM M (Γ := Ctx.nil V) i :=
  fun _ h => False.elim h

theorem InM.more {M : V} {Γ : Ctx V} {i : Γ.I} {y : V}
    (hi : InM M (Γ := Γ) i) (hy : y ∈ M) : InM M (Γ := Γ.more) (i, y) := by
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact hy
  · exact hi x hx

theorem InM.weaken {M : V} {Γ Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f)
    {i : Δ.I} (hi : InM M (Γ := Δ) i) : InM M (Γ := Γ) (f i) :=
  fun x hx => hi (fun j => x (f j)) (hf x hx)

/- Uniform parameter-free first-order definability over a class `C` of sets `M`. -/
mutual
inductive UT (C : V → Prop) : (Γ : Ctx V) → (V → Γ.I → V) → Prop
| var {Γ : Ctx V} {x : Γ.I → V} : Γ.var x → UT C Γ (fun _ i => x i)
| unique {Γ : Ctx V} {f : V → Γ.I → V} {p : V → Γ.I → V → Prop} :
    UP C Γ.more (fun M i => p M i.1 i.2) →
    (∀ M, C M → ∀ i, InM M (Γ := Γ) i → f M i ∈ M ∧ ∀ y, y ∈ M → (p M i y ↔ y = f M i)) →
    UT C Γ f
| congr {Γ : Ctx V} {f g : V → Γ.I → V} :
    UT C Γ f → (∀ M, C M → ∀ i, InM M (Γ := Γ) i → f M i = g M i) → UT C Γ g

inductive UP (C : V → Prop) : (Γ : Ctx V) → (V → Γ.I → Prop) → Prop
| mem {Γ : Ctx V} {x y} : UT C Γ x → UT C Γ y → UP C Γ (fun M i => x M i ∈ y M i)
| eq {Γ : Ctx V} {x y} : UT C Γ x → UT C Γ y → UP C Γ (fun M i => x M i = y M i)
| neg {Γ : Ctx V} {p} : UP C Γ p → UP C Γ (fun M i => ¬ p M i)
| and {Γ : Ctx V} {p q} : UP C Γ p → UP C Γ q → UP C Γ (fun M i => p M i ∧ q M i)
| or {Γ : Ctx V} {p q} : UP C Γ p → UP C Γ q → UP C Γ (fun M i => p M i ∨ q M i)
| imp {Γ : Ctx V} {p q} : UP C Γ p → UP C Γ q → UP C Γ (fun M i => p M i → q M i)
| iff {Γ : Ctx V} {p q} : UP C Γ p → UP C Γ q → UP C Γ (fun M i => p M i ↔ q M i)
| all {Γ : Ctx V} {p : V → Γ.I → V → Prop} :
    UP C Γ.more (fun M i => p M i.1 i.2) → UP C Γ (fun M i => ∀ x, x ∈ M → p M i x)
| ex {Γ : Ctx V} {p : V → Γ.I → V → Prop} :
    UP C Γ.more (fun M i => p M i.1 i.2) → UP C Γ (fun M i => ∃ x, x ∈ M ∧ p M i x)
| congr {Γ : Ctx V} {p q} :
    UP C Γ p → (∀ M, C M → ∀ i, InM M (Γ := Γ) i → (p M i ↔ q M i)) → UP C Γ q
end

mutual
theorem UT.move {C : V → Prop} {Γ : Ctx V} {x : V → Γ.I → V} (hx : UT C Γ x)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    UT C Δ (fun M i => x M (f i)) :=
  match hx with
  | .var h => .var (hf _ h)
  | .unique h e => .unique (h.move hf.more) (fun M hM i hi => e M hM (f i) (hi.weaken hf))
  | .congr h e => .congr (h.move hf) (fun M hM i hi => e M hM (f i) (hi.weaken hf))

theorem UP.move {C : V → Prop} {Γ : Ctx V} {p : V → Γ.I → Prop} (hp : UP C Γ p)
    {Δ : Ctx V} {f : Δ.I → Γ.I} (hf : Weaken Γ Δ f) :
    UP C Δ (fun M i => p M (f i)) :=
  match hp with
  | .mem a b => .mem (a.move hf) (b.move hf)
  | .eq a b => .eq (a.move hf) (b.move hf)
  | .neg a => .neg (a.move hf)
  | .and a b => .and (a.move hf) (b.move hf)
  | .or a b => .or (a.move hf) (b.move hf)
  | .imp a b => .imp (a.move hf) (b.move hf)
  | .iff a b => .iff (a.move hf) (b.move hf)
  | .all a => .all (a.move hf.more)
  | .ex a => .ex (a.move hf.more)
  | .congr a e => .congr (a.move hf) (fun M hM i hi => e M hM (f i) (hi.weaken hf))
end

theorem UT.last {C : V → Prop} {Γ : Ctx V} : UT C Γ.more (fun _ i => i.2) := .var (.inl rfl)
theorem UT.old {C : V → Prop} {Γ : Ctx V} {x : V → Γ.I → V} (h : UT C Γ x) :
    UT C Γ.more (fun M i => x M i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun _ hx => .inr ⟨_, hx, rfl⟩
theorem UP.old {C : V → Prop} {Γ : Ctx V} {p : V → Γ.I → Prop} (h : UP C Γ p) :
    UP C Γ.more (fun M i => p M i.1) :=
  h.move (Δ := Γ.more) (f := Prod.fst) fun _ hx => .inr ⟨_, hx, rfl⟩

theorem UT.inM {C : V → Prop} {Γ : Ctx V} {x : V → Γ.I → V} (hx : UT C Γ x)
    {M : V} (hM : C M) {i : Γ.I} (hi : InM M (Γ := Γ) i) : x M i ∈ M :=
  match hx with
  | .var h => hi _ h
  | .unique _ e => (e M hM i hi).1
  | .congr h e => e M hM i hi ▸ h.inM hM hi

theorem UP.ball {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a : V → Γ.I → V} {p : V → Γ.I → V → Prop}
    (da : UT C Γ a) (dp : UP C Γ.more (fun M i => p M i.1 i.2)) :
    UP C Γ (fun M i => ∀ x, x ∈ a M i → p M i x) :=
  .congr (.all (p := fun M i x => x ∈ a M i → p M i x) (.imp (.mem .last da.old) dp))
    (fun M hM _ hi =>
      ⟨fun h x hx => h x (hC M hM _ (da.inM hM hi) x hx) hx, fun h x _ hx => h x hx⟩)

theorem UP.bex {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a : V → Γ.I → V} {p : V → Γ.I → V → Prop}
    (da : UT C Γ a) (dp : UP C Γ.more (fun M i => p M i.1 i.2)) :
    UP C Γ (fun M i => ∃ x, x ∈ a M i ∧ p M i x) :=
  .congr (.ex (p := fun M i x => x ∈ a M i ∧ p M i x) (.and (.mem .last da.old) dp))
    (fun M hM _ hi =>
      ⟨fun ⟨x, _, hxa, hp⟩ => ⟨x, hxa, hp⟩, fun ⟨x, hxa, hp⟩ => ⟨x, hC M hM _ (da.inM hM hi) x hxa, hxa, hp⟩⟩)

theorem UT.sub {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {a b : V → Γ.I → V} (da : UT C Γ a) (db : UT C Γ b) :
    UP C Γ (fun M i => a M i ⊆ b M i) :=
  UP.ball hC da (.mem .last db.old)

structure NamesU {Γ : Ctx V} {α : Type} (v : Γ.I → α → V) : Prop where
  variableAt : ∀ x, Γ.var x → ∃ a, ∀ i, v i a = x i

omit [ZF V] in
theorem NamesU.more {Γ : Ctx V} {α : Type} {v : Γ.I → α → V}
    (h : NamesU (Γ := Γ) v) :
    NamesU (Γ := Γ.more) (fun i => extendEnv (v i.1) i.2) := by
  constructor
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact ⟨none, fun _ => rfl⟩
  · obtain ⟨a, ha⟩ := h.variableAt x hx
    exact ⟨some a, fun i => ha i.1⟩

private def lift2 {α : Type} : Option α → Option (Option α)
  | none => none
  | some a => some (some a)

/- Uniform compilation of `UT` and `UP` into a SINGLE `Bk.Formula` valid across all `M` with `C M`. -/
mutual
theorem UT.compile {C : V → Prop} {Γ : Ctx V} {t : V → Γ.I → V} (ht : UT C Γ t)
    {α : Type} {v : Γ.I → α → V} (hn : NamesU (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ M, C M → ∀ i, InM M (Γ := Γ) i → ∀ y, y ∈ M →
      (φ.sat M (extendEnv (v i) y) ↔ y = t M i) := by
  match ht with
  | .var hx =>
    obtain ⟨a, ha⟩ := hn.variableAt _ hx
    exact ⟨.eq none (some a), fun _ _ i _ y _ => by simp [Formula.sat, extendEnv, ha i]⟩
  | .unique dp hu =>
    obtain ⟨φ, hφ⟩ := dp.compile hn.more
    refine ⟨φ, fun M hM i hi y hy => ?_⟩
    exact (hφ M hM (i, y) (hi.more hy)).trans ((hu M hM i hi).2 y hy)
  | .congr h he =>
    obtain ⟨φ, hφ⟩ := h.compile hn
    exact ⟨φ, fun M hM i hi y hy => (hφ M hM i hi y hy).trans (by rw [he M hM i hi])⟩

theorem UP.compile {C : V → Prop} {Γ : Ctx V} {p : V → Γ.I → Prop} (hp : UP C Γ p)
    {α : Type} {v : Γ.I → α → V} (hn : NamesU (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ M, C M → ∀ i, InM M (Γ := Γ) i → (φ.sat M (v i) ↔ p M i) := by
  match hp with
  | .mem hx hy =>
    obtain ⟨φx, hφx⟩ := hx.compile hn
    obtain ⟨φy, hφy⟩ := hy.compile hn
    refine ⟨exSat (φx.and (exSat ((φy.mapVar lift2).and (.mem (some none) none)))), fun M hM i hi => ?_⟩
    simp only [Formula.sat_ex, Formula.sat, Formula.sat_mapVar]
    have hfun : ∀ u w, (fun o => extendEnv (extendEnv (v i) u) w (lift2 o)) = extendEnv (v i) w := by
      intro u w; funext o; cases o <;> rfl
    constructor
    · rintro ⟨u, huM, hu, w, hwM, hw, huw⟩
      rw [hfun u w] at hw
      have hux : u = _ := (hφx M hM i hi u huM).mp hu
      have hwy : w = _ := (hφy M hM i hi w hwM).mp hw
      exact hux ▸ hwy ▸ huw
    · intro hmem
      have hxM := hx.inM hM hi
      have hyM := hy.inM hM hi
      refine ⟨_, hxM, (hφx M hM i hi _ hxM).mpr rfl, _, hyM, ?_, hmem⟩
      rw [hfun]
      exact (hφy M hM i hi _ hyM).mpr rfl
  | .eq hx hy =>
    obtain ⟨φx, hφx⟩ := hx.compile hn
    obtain ⟨φy, hφy⟩ := hy.compile hn
    refine ⟨exSat (φx.and (exSat ((φy.mapVar lift2).and (.eq (some none) none)))), fun M hM i hi => ?_⟩
    simp only [Formula.sat_ex, Formula.sat, Formula.sat_mapVar]
    have hfun : ∀ u w, (fun o => extendEnv (extendEnv (v i) u) w (lift2 o)) = extendEnv (v i) w := by
      intro u w; funext o; cases o <;> rfl
    constructor
    · rintro ⟨u, huM, hu, w, hwM, hw, huw⟩
      rw [hfun u w] at hw
      have hux : u = _ := (hφx M hM i hi u huM).mp hu
      have hwy : w = _ := (hφy M hM i hi w hwM).mp hw
      exact hux ▸ hwy ▸ huw
    · intro heq
      have hxM := hx.inM hM hi
      have hyM := hy.inM hM hi
      refine ⟨_, hxM, (hφx M hM i hi _ hxM).mpr rfl, _, hyM, ?_, heq⟩
      rw [hfun]
      exact (hφy M hM i hi _ hyM).mpr rfl
  | .neg a =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    exact ⟨φ.neg, fun M hM i hi => not_congr (hφ M hM i hi)⟩
  | .and a b =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    obtain ⟨ψ, hψ⟩ := b.compile hn
    exact ⟨φ.and ψ, fun M hM i hi => and_congr (hφ M hM i hi) (hψ M hM i hi)⟩
  | .or a b =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    obtain ⟨ψ, hψ⟩ := b.compile hn
    exact ⟨φ.or ψ, fun M hM i hi => Formula.sat_or.trans (or_congr (hφ M hM i hi) (hψ M hM i hi))⟩
  | .imp a b =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    obtain ⟨ψ, hψ⟩ := b.compile hn
    exact ⟨φ.imp ψ, fun M hM i hi => Formula.sat_imp.trans (imp_congr (hφ M hM i hi) (hψ M hM i hi))⟩
  | .iff a b =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    obtain ⟨ψ, hψ⟩ := b.compile hn
    exact ⟨φ.equiv ψ, fun M hM i hi => Formula.sat_equiv.trans (iff_congr (hφ M hM i hi) (hψ M hM i hi))⟩
  | .all a =>
    obtain ⟨φ, hφ⟩ := a.compile hn.more
    refine ⟨.all φ, fun M hM i hi => ?_⟩
    simp only [Formula.sat]
    exact forall_congr' fun x => imp_congr_right fun hx => hφ M hM (i, x) (hi.more hx)
  | .ex a =>
    obtain ⟨φ, hφ⟩ := a.compile hn.more
    refine ⟨exSat φ, fun M hM i hi => ?_⟩
    simp only [Formula.sat_ex]
    exact exists_congr fun x => and_congr_right fun hx => hφ M hM (i, x) (hi.more hx)
  | .congr a he =>
    obtain ⟨φ, hφ⟩ := a.compile hn
    exact ⟨φ, fun M hM i hi => (hφ M hM i hi).trans (he M hM i hi)⟩
end

theorem UP.emb0 {C : V → Prop} {p : V → Prop}
    (hp : UP C (Ctx.nil V) (fun M _ => p M))
    {M N e : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e) :
    p M ↔ p N := by
  let v : (Ctx.nil V).I → Empty → V := fun _ => Empty.elim
  have hn : NamesU (Γ := Ctx.nil V) v := ⟨fun _ h => False.elim h⟩
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have h1 := hφ M hCM () (InM.nil M ())
  have h2 := hφ N hCN () (InM.nil N ())
  have h3 := ee.2 φ Empty.elim (fun e => Empty.elim e)
  have hfun : (fun i : Empty => app e (Empty.elim i)) = Empty.elim := funext fun i => Empty.elim i
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

theorem UP.emb1 {C : V → Prop} {p : V → V → Prop}
    (hp : UP C (Ctx.nil V).more (fun M i => p M i.2))
    {M N e x : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e) (hx : x ∈ M) :
    p M x ↔ p N (app e x) := by
  let v : (Ctx.nil V).more.I → Unit → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨(), fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have h1 := hφ M hCM ((), x) ((InM.nil M ()).more hx)
  have h2 := hφ N hCN ((), app e x) ((InM.nil N ()).more (ee.1.app hx))
  have h3 := ee.2 φ (v ((), x)) (fun _ => hx)
  exact h1.symm.trans (h3.trans h2)

theorem UP.emb2 {C : V → Prop} {p : V → V → V → Prop}
    (hp : UP C (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {M N e x y : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (hx : x ∈ M) (hy : y ∈ M) :
    p M x y ↔ p N (app e x) (app e y) := by
  let v : (Ctx.nil V).more.more.I → Bool → V := fun i b => if b then i.1.2 else i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h, rfl⟩)
    · exact ⟨false, fun _ => rfl⟩
    · rcases h with rfl | ⟨_, h2, _⟩
      · exact ⟨true, fun _ => rfl⟩
      · exact h2.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app e x), app e y) :=
    ((InM.nil N ()).more (ee.1.app hx)).more (ee.1.app hy)
  have h1 := hφ M hCM (((), x), y) hiM
  have h2 := hφ N hCN (((), app e x), app e y) hiN
  have hvM : ∀ b, v (((), x), y) b ∈ M := fun b => by cases b <;> assumption
  have h3 := ee.2 φ (v (((), x), y)) hvM
  have hfun : (fun b => app e (v (((), x), y) b)) = v (((), app e x), app e y) := by
    funext b; cases b <;> rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

theorem UT.emb0 {C : V → Prop} {c : V → V}
    (hc : UT C (Ctx.nil V) (fun M _ => c M))
    {M N e : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e) :
    app e (c M) = c N := by
  have h0 : UP C (Ctx.nil V).more (fun M i => i.2 = c M) := .eq .last hc.old
  exact (UP.emb1 (p := fun M x => x = c M) h0 hCM hCN ee (hc.inM hCM (InM.nil M ()))).mp rfl

theorem UT.emb1 {C : V → Prop} {f : V → V → V}
    (hf : UT C (Ctx.nil V).more (fun M i => f M i.2))
    {M N e x : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e) (hx : x ∈ M) :
    app e (f M x) = f N (app e x) := by
  have h2 : UP C (Ctx.nil V).more.more (fun M i => i.2 = f M i.1.2) := .eq .last hf.old
  have hfxM : f M x ∈ M := hf.inM hCM ((InM.nil M ()).more hx)
  exact (UP.emb2 (p := fun M x y => y = f M x) h2 hCM hCN ee hx hfxM).mp rfl

theorem UT.emb2 {C : V → Prop} {f : V → V → V → V}
    (hf : UT C (Ctx.nil V).more.more (fun M i => f M i.1.2 i.2))
    {M N e x y : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (hx : x ∈ M) (hy : y ∈ M) :
    app e (f M x y) = f N (app e x) (app e y) := by
  let v : (Ctx.nil V).more.more.I → Bool → V := fun i b => if b then i.1.2 else i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h, rfl⟩)
    · exact ⟨false, fun _ => rfl⟩
    · rcases h with rfl | ⟨_, h2, _⟩
      · exact ⟨true, fun _ => rfl⟩
      · exact h2.elim
  obtain ⟨φ, hφ⟩ := hf.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app e x), app e y) :=
    ((InM.nil N ()).more (ee.1.app hx)).more (ee.1.app hy)
  have hfM : f M x y ∈ M := hf.inM hCM hiM
  have hsatM : φ.sat M (extendEnv (v (((), x), y)) (f M x y)) :=
    (hφ M hCM (((), x), y) hiM _ hfM).mpr rfl
  have hvM : ∀ o, extendEnv (v (((), x), y)) (f M x y) o ∈ M := fun o => match o with
    | none => hfM
    | some true => hx
    | some false => hy
  have hsatN := (ee.2 φ _ hvM).mp hsatM
  have hfun : (fun o => app e (extendEnv (v (((), x), y)) (f M x y) o)) =
      extendEnv (v (((), app e x), app e y)) (app e (f M x y)) := by
    funext o; cases o with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hfun] at hsatN
  exact (hφ N hCN (((), app e x), app e y) hiN _ (ee.1.app hfM)).mp hsatN

/-! ## Section 3: `OneExtendible` and Automatic `ClosedRank` / `Thin` Closure -/

/-- A rank height `κ` is closed if it is an uncountable limit ordinal and no subset
of any `x ∈ V_κ` surjects onto `κ`. -/
structure ClosedRank (κ : V) : Prop where
  ord : Ord κ
  omega_mem : omega V ∈ κ
  limit : ∀ α, α ∈ κ → succ α ∈ κ
  no_surj_vRank : ∀ x, x ∈ vRank κ → ∀ s, s ⊆ x → ∀ g, ¬ Onto g s κ

theorem ClosedRank.thin {κ : V} (cκ : ClosedRank κ) : Thin κ := by
  intro a ha s hs g hg
  have hcl := vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit
  have haV : a ∈ vRank κ := ord_mem_vRank cκ.ord ha
  have hp2 : pow (pow a) ∈ vRank κ := hcl.2.2.2.1 (hcl.2.2.2.1 haV)
  exact cκ.no_surj_vRank _ hp2 s hs g hg

/-- `κ` is **1-extendible** (`∃ H p, p : V_{κ+1} ≺ V_{H+1}` with `crit(p) = κ`). -/
def OneExtendible (κ : V) : Prop :=
  Ord κ ∧ ∃ H p, Ord H ∧ ElemEmb (vRank (succ κ)) (vRank (succ H)) p ∧ CriticalAt p κ

/-- Helper: `IsLimVSucc M` means `M = vRank (succ κ)` for an uncountable limit ordinal `κ`. -/
def IsLimVSucc (M : V) : Prop :=
  ∃ κ, Ord κ ∧ omega V ∈ κ ∧ (∀ α, α ∈ κ → succ α ∈ κ) ∧ M = vRank (succ κ)

theorem IsLimVSucc.trans {M : V} (h : IsLimVSucc M) : TransSet M := by
  obtain ⟨κ, oκ, _, _, rfl⟩ := h
  exact trans_vRank oκ.succ

/-- Basic relational `UP` predicates valid on ANY transitive class `C`. -/
theorem UP.transSet {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT C Γ x) :
    UP C Γ (fun M i => TransSet (x M i)) :=
  UP.ball hC dx (UT.sub hC .last dx.old)

theorem UP.ord {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x : V → Γ.I → V} (dx : UT C Γ x) :
    UP C Γ (fun M i => Ord (x M i)) :=
  .and (UP.transSet hC dx) (UP.ball hC dx (UP.transSet hC .last))

theorem UP.isUp {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x y z : V → Γ.I → V}
    (dx : UT C Γ x) (dy : UT C Γ y) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = up (x M i) (y M i)) :=
  .congr (.all (p := fun M i w => w ∈ z M i ↔ w = x M i ∨ w = y M i)
    (.iff (.mem .last dz.old) (.or (.eq .last dx.old) (.eq .last dy.old))))
    (fun M hM i hi => by
      have hxM := dx.inM hM hi
      have hyM := dy.inM hM hi
      have hzM := dz.inM hM hi
      constructor
      · intro h; apply ext; intro w; rw [mem_up]
        by_cases hwM : w ∈ M
        · exact h w hwM
        · constructor
          · intro hwz; exact (hwM (hC M hM _ hzM w hwz)).elim
          · rintro (rfl | rfl)
            · exact (hwM hxM).elim
            · exact (hwM hyM).elim
      · intro heq w _; rw [heq]; exact mem_up)

theorem UP.isOp {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {x y z : V → Γ.I → V}
    (dx : UT C Γ x) (dy : UT C Γ y) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = op (x M i) (y M i)) :=
  .congr (.ex (p := fun M i s1 => ∃ s2, s2 ∈ M ∧
      s1 = up (x M i) (x M i) ∧ s2 = up (x M i) (y M i) ∧ z M i = up s1 s2)
    (.ex (p := fun M (i : Γ.more.I) s2 =>
      i.2 = up (x M i.1) (x M i.1) ∧ s2 = up (x M i.1) (y M i.1) ∧ z M i.1 = up i.2 s2)
      (.and (UP.isUp hC dx.old.old dx.old.old UT.last.old)
        (.and (UP.isUp hC dx.old.old dy.old.old .last)
          (UP.isUp hC UT.last.old .last dz.old.old)))))
    (fun M hM i hi => by
      have hzM := dz.inM hM hi
      constructor
      · rintro ⟨s1, _, s2, _, rfl, rfl, h3⟩; exact h3
      · intro heq
        have hs1 : up (x M i) (x M i) ∈ M := hC M hM _ hzM _ (heq ▸ mem_up.mpr (.inl rfl))
        have hs2 : up (x M i) (y M i) ∈ M := hC M hM _ hzM _ (heq ▸ mem_up.mpr (.inr rfl))
        exact ⟨_, hs1, _, hs2, rfl, rfl, heq⟩)

theorem UP.isPow {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    (hsub : ∀ M, C M → ∀ x y, x ∈ M → y ⊆ x → y ∈ M)
    {Γ : Ctx V} {x z : V → Γ.I → V} (dx : UT C Γ x) (dz : UT C Γ z) :
    UP C Γ (fun M i => z M i = pow (x M i)) :=
  .congr (.all (p := fun M i w => w ∈ z M i ↔ w ⊆ x M i)
    (.iff (.mem .last dz.old) (UT.sub hC .last dx.old)))
    (fun M hM i hi => by
      have hxM := dx.inM hM hi
      have hzM := dz.inM hM hi
      constructor
      · intro h; apply ext; intro w; rw [mem_pow]
        by_cases hwM : w ∈ M
        · exact h w hwM
        · exact ⟨fun hwz => (hwM (hC M hM _ hzM w hwz)).elim,
                 fun hwx => (hwM (hsub M hM _ _ hxM hwx)).elim⟩
      · intro heq w _; rw [heq]; exact mem_pow)

theorem UP.isFun {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {g a b : V → Γ.I → V}
    (dg : UT C Γ g) (da : UT C Γ a) (db : UT C Γ b) :
    UP C Γ (fun M i => IsFun (g M i) (a M i) (b M i)) := by
  let P1 : V → Γ.I → Prop := fun M i =>
    ∀ z, z ∈ g M i → ∃ x, x ∈ a M i ∧ ∃ y, y ∈ b M i ∧ z = op x y
  let P2 : V → Γ.I → Prop := fun M i =>
    ∀ x, x ∈ a M i → ∃ y, y ∈ b M i ∧ (∃ p, p ∈ g M i ∧ p = op x y) ∧
      ∀ y', y' ∈ b M i → (∃ p, p ∈ g M i ∧ p = op x y') → y' = y
  have dP1 : UP C Γ P1 :=
    UP.ball hC dg (UP.bex hC da.old (UP.bex hC db.old.old
      (UP.isOp hC UT.last.old .last UT.last.old.old)))
  have dP2 : UP C Γ P2 :=
    UP.ball hC da (UP.bex hC db.old
      (.and (UP.bex hC dg.old.old (UP.isOp hC UT.last.old.old UT.last.old .last))
        (UP.ball hC db.old.old (.imp
          (UP.bex hC dg.old.old.old (UP.isOp hC UT.last.old.old.old UT.last.old .last))
          (.eq .last UT.last.old)))))
  refine .congr (.and dP1 dP2) (fun M _ i _ => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    have hE : ∀ x, x ∈ a M i → app (g M i) x ∈ b M i ∧
        ∀ z, op x z ∈ g M i ↔ z = app (g M i) x := by
      intro x hx
      obtain ⟨y, hyb, ⟨p, hpg, rfl⟩, huniq⟩ := h2 x hx
      have heq : app (g M i) x = y := by
        unfold app
        refine desc_eq hpg fun y' hy' => ?_
        obtain ⟨x', _, y2, hy2b, hop⟩ := h1 _ hy'
        obtain ⟨_, heqy⟩ := op_inj hop
        exact huniq y' (heqy.symm ▸ hy2b) ⟨_, hy', rfl⟩
      rw [heq]
      refine ⟨hyb, fun z => ⟨fun hz => ?_, fun e => e ▸ hpg⟩⟩
      obtain ⟨x', _, y2, hy2b, hop⟩ := h1 _ hz
      obtain ⟨_, heqy⟩ := op_inj hop
      exact huniq z (heqy.symm ▸ hy2b) ⟨_, hz, rfl⟩
    refine ⟨ext fun z => ?_, fun x hx => (hE x hx).1⟩
    rw [mem_graph (by definable)]
    constructor
    · intro hz
      obtain ⟨x, hxa, y, _, rfl⟩ := h1 z hz
      exact ⟨x, hxa, congrArg (op x) (((hE x hxa).2 y).mp hz)⟩
    · rintro ⟨x, hxa, rfl⟩
      exact ((hE x hxa).2 _).mpr rfl
  · intro hf
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨x, hxa, rfl⟩ := hf.mem.mp hz
      exact ⟨x, hxa, app (g M i) x, hf.app hxa, rfl⟩
    · intro x hxa
      refine ⟨app (g M i) x, hf.app hxa, ⟨op x (app (g M i) x), hf.op_mem.mpr ⟨hxa, rfl⟩, rfl⟩, ?_⟩
      rintro y' _ ⟨p, hpg, rfl⟩
      exact (hf.op_mem.mp hpg).2

theorem UP.isOnto {C : V → Prop} (hC : ∀ M, C M → TransSet M)
    {Γ : Ctx V} {g a b : V → Γ.I → V}
    (dg : UT C Γ g) (da : UT C Γ a) (db : UT C Γ b) :
    UP C Γ (fun M i => Onto (g M i) (a M i) (b M i)) := by
  let S : V → Γ.I → Prop := fun M i =>
    ∀ y, y ∈ b M i → ∃ x, x ∈ a M i ∧ ∃ p, p ∈ g M i ∧ p = op x y
  have dS : UP C Γ S :=
    UP.ball hC db (UP.bex hC da.old
      (UP.bex hC dg.old.old (UP.isOp hC UT.last.old UT.last.old.old .last)))
  refine .congr (.and (UP.isFun hC dg da db) dS) (fun M _ i _ => ?_)
  constructor
  · rintro ⟨hf, hsurj⟩
    refine ⟨hf, fun y hy => ?_⟩
    obtain ⟨x, hxa, p, hpg, rfl⟩ := hsurj y hy
    exact ⟨x, hxa, ((hf.op_mem.mp hpg).2).symm⟩
  · rintro ⟨hf, hsurj⟩
    refine ⟨hf, fun y hy => ?_⟩
    obtain ⟨x, hxa, rfl⟩ := hsurj y hy
    exact ⟨x, hxa, op x (app (g M i) x), hf.op_mem.mpr ⟨hxa, rfl⟩, rfl⟩

/-- `OneExtendible` implies `app p κ = H`, `κ ∈ H`, pointwise fixation of `vRank κ`,
and `ClosedRank κ ∧ ClosedRank H`. -/
theorem OneExtendible.props {κ H p : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    app p κ = H ∧ κ ∈ H ∧ (∀ x, x ∈ vRank κ → app p x = x) ∧
    ClosedRank κ ∧ ClosedRank H := by
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  have hM : TransSet (vRank (succ κ)) := trans_vRank oκ.succ
  have hN : TransSet (vRank (succ H)) := trans_vRank oH.succ
  -- 1. `app p κ = H` and `κ ∈ H`.
  let maxOrdF : Formula Unit :=
    (ordSatF ()).and (Formula.all ((ordSatF none).imp (subSatF none (some ()))))
  have hmax_sat : maxOrdF.sat (vRank (succ κ)) (fun _ => κ) := by
    simp only [maxOrdF, Formula.sat, Formula.sat_imp]
    refine ⟨(ordSatF_spec hM hκM).mpr oκ, fun y hyM hyo => ?_⟩
    have oy := (ordSatF_spec hM hyM).mp hyo
    have hys : y ∈ succ κ := ord_of_mem_vRank oκ.succ oy hyM
    apply (subSatF_spec hM (x := none) (y := some ()) (v := extendEnv (fun _ => κ) y) hyM).mpr
    rcases mem_succ.mp hys with hlt | rfl
    · exact oκ.mem_subset hlt
    · exact fun _ h => h
  have hpmax := (ep.2 maxOrdF (fun _ => κ) (fun _ => hκM)).mp hmax_sat
  simp only [maxOrdF, Formula.sat, Formula.sat_imp] at hpmax
  have hpκM : app p κ ∈ vRank (succ H) := ep.1.app hκM
  have opκ : Ord (app p κ) := (ordSatF_spec hN hpκM).mp hpmax.1
  have hpκ_le : app p κ ⊆ H := by
    have hlt := ord_of_mem_vRank oH.succ opκ hpκM
    rcases mem_succ.mp hlt with h | rfl
    · exact oH.mem_subset h
    · exact fun _ h => h
  have hH_le : H ⊆ app p κ :=
    (subSatF_spec hN (x := none) (y := some ()) (v := extendEnv (fun _ => app p κ) H) hHM).mp
      (hpmax.2 H hHM ((ordSatF_spec hN hHM).mpr oH))
  have hpκ_eq : app p κ = H := ext fun z => ⟨hpκ_le z, hH_le z⟩
  have hκ_sub_H : κ ⊆ H := by
    intro x hx
    have h1 := (ep.preserves (hM _ hκM x hx) hκM).mp hx
    rw [cp.2.2 x hx, hpκ_eq] at h1
    exact h1
  have hκH : κ ∈ H := oκ.mem_of_subset_ne oH hκ_sub_H (hpκ_eq ▸ Ne.symm cp.2.1)
  -- 2. `κ` is an uncountable limit ordinal (`omega V ∈ κ` and `∀ α ∈ κ, succ α ∈ κ`).
  have h0inκ : (∅ : V) ∈ κ := by
    rcases oκ.trichotomy ord_empty with h | h | h
    · exact (not_mem_empty _ h).elim
    · have h0in : (∅ : V) ∈ vRank (succ κ) := h ▸ hκM
      have h0_sat : (Formula.all (.neg (.mem none (some ())))).sat (vRank (succ κ)) (fun _ => (∅ : V)) :=
        fun _ _ hz => not_mem_empty _ hz
      have hj0_sat := (ep.2 (Formula.all (.neg (.mem none (some ())))) (fun _ => (∅ : V)) (fun _ => h0in)).mp h0_sat
      have hj0 : app p ∅ = ∅ := ext fun z =>
        ⟨fun hz => (hj0_sat z (hN _ (ep.1.app h0in) z hz) hz).elim, fun hz => (not_mem_empty z hz).elim⟩
      exact (cp.2.1 (h ▸ hj0)).elim
    · exact h
  have hpsucc : ∀ x, succ x ∈ vRank (succ κ) → app p (succ x) = succ (app p x) := by
    intro x hsxM
    have hxM : x ∈ vRank (succ κ) := hM _ hsxM x (self_mem_succ x)
    let φ : Formula Bool :=
      Formula.all ((Formula.mem none (some false)).equiv
        ((Formula.mem none (some true)).or (Formula.eq none (some true))))
    have hsat : φ.sat (vRank (succ κ)) (env2 x (succ x)) := by
      simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2]
      intro z _; exact mem_succ
    have hjsat := (ep.2 φ (env2 x (succ x)) (env2_in hxM hsxM)).mp hsat
    simp only [φ, Formula.sat, Formula.sat_equiv, Formula.sat_or, extendEnv, env2] at hjsat
    apply ext; intro z; rw [mem_succ]
    by_cases hzN : z ∈ vRank (succ H)
    · exact hjsat z hzN
    · constructor
      · intro hz; exact (hzN (hN _ (ep.1.app hsxM) z hz)).elim
      · rintro (hz | rfl)
        · exact (hzN (hN _ (ep.1.app hxM) z hz)).elim
        · exact (hzN (ep.1.app hxM)).elim
  have hκ_lim : ∀ α, α ∈ κ → succ α ∈ κ := by
    intro α hα
    have hs_sub : succ α ⊆ κ := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact oκ.mem_trans hα h
      · exact hα
    rcases (oκ.mem hα).succ.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · have h1 := hpsucc α (heq ▸ hκM)
      rw [cp.2.2 α hα, heq] at h1
      exact (cp.2.1 h1).elim
    · exact (mem_not_self κ (hs_sub κ hgt)).elim
  have hω_sub_κ : omega V ⊆ κ :=
    omega_induction (fun n => n ∈ κ) (by definable) h0inκ (fun n _ hn => hκ_lim n hn)
  have hω_in_κ : omega V ∈ κ := by
    rcases ord_omega.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · let isEmptyF : {α : Type} → α → Formula α := fun a =>
        Formula.all (.neg (.mem none (some a)))
      let isSuccOfF : {α : Type} → α → α → Formula α := fun a b =>
        Formula.all ((Formula.mem none (some b)).equiv
          ((Formula.mem none (some a)).or (Formula.eq none (some a))))
      let ωCharF : Formula Unit :=
        Formula.all ((Formula.mem none (some ())).imp
          ((isEmptyF none).or (exSat ((Formula.mem none (some (some ()))).and
            (isSuccOfF none (some none))))))
      have hω_sat : ωCharF.sat (vRank (succ κ)) (fun _ => κ) := by
        simp only [ωCharF, Formula.sat, Formula.sat_imp, Formula.sat_or, Formula.sat_ex,
          isEmptyF, isSuccOfF, Formula.sat_equiv, extendEnv]
        intro n _ hn
        rw [← heq] at hn
        rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
        · left; intro z _ hz; exact not_mem_empty z hz
        · right; exact ⟨k, hM _ hκM k (heq ▸ hk), heq ▸ hk, fun z _ => mem_succ⟩
      have hpω := (ep.2 ωCharF (fun _ => κ) (fun _ => hκM)).mp hω_sat
      simp only [ωCharF, Formula.sat, Formula.sat_imp, Formula.sat_or, Formula.sat_ex,
        isEmptyF, isSuccOfF, Formula.sat_equiv, extendEnv] at hpω
      rw [hpκ_eq] at hpω
      rcases hpω κ (hN _ hHM κ hκH) hκH with h0' | ⟨k, hkN, _, hsk⟩
      · exact (h0' ∅ (hN _ hHM ∅ (oH.mem_trans hκH (heq ▸ empty_mem_omega))) (heq ▸ empty_mem_omega)).elim
      · have heq_s : κ = succ k := by
          apply ext; intro z; rw [mem_succ]
          by_cases hzN : z ∈ vRank (succ H)
          · exact hsk z hzN
          · constructor
            · intro hz; exact (hzN (hN _ (hN _ hHM κ hκH) z hz)).elim
            · rintro (hz | hzk)
              · exact (hzN (hN _ hkN z hz)).elim
              · exact (hzN (hzk ▸ hkN)).elim
        exact (mem_not_self κ (heq_s ▸ hκ_lim k (heq_s ▸ self_mem_succ k))).elim
    · exact (mem_not_self κ (hω_sub_κ κ hgt)).elim
  have hH_ω : omega V ∈ H := oH.mem_trans hκH hω_in_κ
  have hH_lim : ∀ α, α ∈ H → succ α ∈ H := by
    let limF : Formula Unit :=
      Formula.all ((Formula.mem none (some ())).imp
        (exSat ((Formula.mem none (some (some ()))).and
          (Formula.all ((Formula.mem none (some none)).equiv
            ((Formula.mem none (some (some none))).or (Formula.eq none (some (some none)))))))))
    have hsat : limF.sat (vRank (succ κ)) (fun _ => κ) := by
      simp only [limF, Formula.sat, Formula.sat_imp, Formula.sat_ex, Formula.sat_equiv,
        Formula.sat_or, extendEnv]
      intro α _ hα
      exact ⟨succ α, hM _ hκM _ (hκ_lim α hα), hκ_lim α hα, fun z _ => mem_succ⟩
    have hpsat := (ep.2 limF (fun _ => κ) (fun _ => hκM)).mp hsat
    simp only [limF, Formula.sat, Formula.sat_imp, Formula.sat_ex, Formula.sat_equiv,
      Formula.sat_or, extendEnv] at hpsat
    rw [hpκ_eq] at hpsat
    intro α hα
    obtain ⟨s, hsN, hsH, hseq⟩ := hpsat α (hN _ hHM α hα) hα
    have heq : s = succ α := by
      apply ext; intro z; rw [mem_succ]
      by_cases hzN : z ∈ vRank (succ H)
      · exact hseq z hzN
      · constructor
        · intro hz; exact (hzN (hN _ hsN z hz)).elim
        · rintro (hz | hza)
          · exact (hzN (hN _ (hN _ hHM α hα) z hz)).elim
          · exact (hzN (hza ▸ hN _ hHM α hα)).elim
    exact heq ▸ hsH
  -- 3. `IsLimVSucc` holds for BOTH `vRank (succ κ)` and `vRank (succ H)`.
  have hCκ : IsLimVSucc (vRank (succ κ)) := ⟨κ, oκ, hω_in_κ, hκ_lim, rfl⟩
  have hCH : IsLimVSucc (vRank (succ H)) := ⟨H, oH, hH_ω, hH_lim, rfl⟩
  have hCT : ∀ M : V, IsLimVSucc M → TransSet M := fun _ h => h.trans
  have hIsLimV_sub : ∀ M : V, IsLimVSucc M → ∀ x y : V, x ∈ M → y ⊆ x → y ∈ M := by
    rintro M ⟨θ, oθ, _, _, rfl⟩ x y hx hyx
    exact (mem_vRank_succ_iff oθ).mpr (fun z hz => ((mem_vRank_succ_iff oθ).mp hx) z (hyx z hz))
  have hvRank_fix : ∀ α, α ∈ κ → app p (vRank α) = vRank α := by
    let R : V → V → V → Prop := fun M α w =>
      ∃ sα, sα ∈ M ∧ (∀ z, z ∈ M → (z ∈ sα ↔ z ∈ α ∨ z = α)) ∧
      ∃ t, t ∈ M ∧
        (∀ β, β ∈ sα → ∃ u, u ∈ M ∧ ∃ q, q ∈ t ∧ q = op β u) ∧
        (∃ q, q ∈ t ∧ q = op α w) ∧
        (∀ β, β ∈ sα → ∀ u, u ∈ M → (∃ q, q ∈ t ∧ q = op β u) →
          ∀ z, z ∈ M → (z ∈ u ↔ ∃ γ, γ ∈ β ∧ ∃ v, v ∈ M ∧ (∃ q', q' ∈ t ∧ q' = op γ v) ∧ z ⊆ v))
    have dR : UP IsLimVSucc (Ctx.nil V).more.more (fun M i => R M i.1.2 i.2) := by
      unfold R
      refine .ex (.and (.all (.iff (.mem .last UT.last.old) (.or (.mem .last UT.last.old.old.old) (.eq .last UT.last.old.old.old))))
        (.ex (.and (UP.ball hCT UT.last.old (.ex (UP.bex hCT UT.last.old.old (UP.isOp hCT UT.last.old.old UT.last.old .last))))
          (.and (UP.bex hCT .last (UP.isOp hCT UT.last.old.old.old.old UT.last.old.old.old .last))
            (UP.ball hCT UT.last.old (.all (.imp
              (UP.bex hCT UT.last.old.old (UP.isOp hCT UT.last.old.old UT.last.old .last))
              (.all (.iff (.mem .last UT.last.old)
                (UP.bex hCT UT.last.old.old (.ex (.and
                  (UP.bex hCT UT.last.old.old.old.old.old (UP.isOp hCT UT.last.old.old UT.last.old .last))
                  (UT.sub hCT UT.last.old.old .last)))))))))))))
    have hR_spec : ∀ {M θ α w : V}, Ord θ → omega V ∈ θ → (∀ γ, γ ∈ θ → succ γ ∈ θ) →
        M = vRank (succ θ) → α ∈ θ → w ∈ M → (R M α w ↔ w = vRank α) := by
      intro M θ α w oθ hωθ hlimθ hMeq hαθ hwM
      subst hMeq
      have hMT : TransSet (vRank (succ θ)) := trans_vRank oθ.succ
      constructor
      · rintro ⟨sα, hsαM, hsα_def, t, _, htot, ⟨q, hqt, hqop⟩, hrec⟩
        have hsα_eq : sα = succ α := by
          apply ext; intro z; rw [mem_succ]
          by_cases hzM : z ∈ vRank (succ θ)
          · exact hsα_def z hzM
          · constructor
            · intro hz; exact (hzM (hMT _ hsαM z hz)).elim
            · rintro (hz | rfl)
              · exact (hzM (hMT _ (ord_mem_vRank oθ.succ (mem_succ.mpr (.inl hαθ))) z hz)).elim
              · exact (hzM (ord_mem_vRank oθ.succ (mem_succ.mpr (.inl hαθ)))).elim
        rw [hsα_eq] at htot hrec
        have hind : ∀ β, β ∈ succ α → ∀ u, u ∈ vRank (succ θ) → op β u ∈ t → u = vRank β := by
          refine (oθ.mem hαθ).succ.induction
            (fun β => ∀ u, u ∈ vRank (succ θ) → op β u ∈ t → u = vRank β)
            (by definable) ?_
          intro β hβ ih u huM hβu
          have oβ := (oθ.mem hαθ).succ.mem hβ
          have hu_iff := hrec β hβ u huM ⟨_, hβu, rfl⟩
          apply ext; intro z
          rw [mem_vRank_iff oβ]
          constructor
          · intro hzu
            obtain ⟨γ, hγβ, v, hvM, ⟨_, hγv, rfl⟩, hzv⟩ := (hu_iff z (hMT u huM z hzu)).mp hzu
            have hv_eq : v = vRank γ := ih γ hγβ v hvM hγv
            exact ⟨γ, hγβ, hv_eq ▸ hzv⟩
          · rintro ⟨γ, hγβ, hzv⟩
            have hγs : γ ∈ succ α := (oθ.mem hαθ).succ.mem_trans hβ hγβ
            obtain ⟨v, hvM, _, hγv, rfl⟩ := htot γ hγs
            have hv_eq : v = vRank γ := ih γ hγβ v hvM hγv
            have hγθ : γ ∈ θ := by
              rcases mem_succ.mp hβ with h1 | rfl
              · exact oθ.mem_trans hαθ ((oθ.mem hαθ).mem_trans h1 hγβ)
              · exact oθ.mem_trans hαθ hγβ
            have hzM : z ∈ vRank (succ θ) :=
              hIsLimV_sub _ ⟨θ, oθ, hωθ, hlimθ, rfl⟩ (vRank γ) z
                (vRank_mem_vRank oθ.succ (mem_succ.mpr (.inl hγθ))) hzv
            exact (hu_iff z hzM).mpr ⟨γ, hγβ, v, hvM, ⟨_, hγv, rfl⟩, hv_eq.symm ▸ hzv⟩
        exact hind α (self_mem_succ α) w hwM (hqop ▸ hqt)
      · rintro rfl
        have hsαθ : succ α ∈ θ := hlimθ α hαθ
        have hsαM : succ α ∈ vRank (succ θ) := ord_mem_vRank oθ.succ (mem_succ.mpr (.inl hsαθ))
        have htM : vTable (succ α) ∈ vRank (succ θ) :=
          vRank_mono_mem oθ.succ (self_mem_succ θ) _ (vRank_limit_vTable oθ hωθ hlimθ hαθ)
        have dt : T₁ (recVal (succ α) (fun x y => x ∈ y) vStep) :=
          defRecVal _ (by definable) vStep_df
        have hop_iff : ∀ β u, op β u ∈ vTable (succ α) ↔ β ∈ succ α ∧ u = vRank β := by
          intro β u
          rw [vTable, recGraph, op_mem_graph dt]
          refine and_congr_right fun hβ => ?_
          rw [← app_recGraph (by definable) vStep_df hβ]
          have hagr := vTable_agree (oθ.mem hsαθ) (oθ.mem (oθ.mem_trans hsαθ hβ)).succ hβ (self_mem_succ β)
          change u = app (vTable (succ α)) β ↔ _
          rw [hagr]; rfl
        refine ⟨succ α, hsαM, fun z _ => mem_succ, vTable (succ α), htM, ?_, ?_, ?_⟩
        · intro β hβ
          have hvM : vRank β ∈ vRank (succ θ) :=
            vRank_mem_vRank oθ.succ (mem_succ.mpr (.inl (oθ.mem_trans hsαθ hβ)))
          exact ⟨vRank β, hvM, op β (vRank β), (hop_iff β (vRank β)).mpr ⟨hβ, rfl⟩, rfl⟩
        · exact ⟨op α (vRank α), (hop_iff α (vRank α)).mpr ⟨self_mem_succ α, rfl⟩, rfl⟩
        · intro β hβ u _ ⟨_, hβu, rfl⟩ z _
          have hu_eq : u = vRank β := ((hop_iff β u).mp hβu).2
          rw [hu_eq, mem_vRank_iff ((oθ.mem hsαθ).mem hβ)]
          constructor
          · rintro ⟨γ, hγβ, hzv⟩
            have hγs : γ ∈ succ α := (oθ.mem hsαθ).mem_trans hβ hγβ
            have hvM : vRank γ ∈ vRank (succ θ) :=
              vRank_mem_vRank oθ.succ (mem_succ.mpr (.inl (oθ.mem_trans hsαθ hγs)))
            exact ⟨γ, hγβ, vRank γ, hvM, ⟨_, (hop_iff γ (vRank γ)).mpr ⟨hγs, rfl⟩, rfl⟩, hzv⟩
          · rintro ⟨γ, hγβ, v, _, ⟨_, hγv, rfl⟩, hzv⟩
            exact ⟨γ, hγβ, ((hop_iff γ v).mp hγv).2 ▸ hzv⟩
    intro α hα
    have hαM : α ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (mem_succ.mpr (.inl hα))
    have hvM : vRank α ∈ vRank (succ κ) := vRank_mem_vRank oκ.succ (mem_succ.mpr (.inl hα))
    have h1 := (hR_spec oκ hω_in_κ hκ_lim rfl hα hvM).mpr rfl
    have h2 := (UP.emb2 dR hCκ hCH ep hαM hvM).mp h1
    rw [cp.2.2 α hα] at h2
    exact (hR_spec oH hH_ω hH_lim rfl (oH.mem_trans hκH hα) (ep.1.app hvM)).mp h2
  -- 4. `∀ x ∈ vRank κ, app p x = x` by ordinal induction on `α ∈ κ`.
  have hfix_vRank : ∀ α, α ∈ κ → ∀ x, x ∈ vRank α → app p x = x := by
    refine oκ.induction (fun α => ∀ x, x ∈ vRank α → app p x = x) (by definable) ?_
    intro α hα ih x hx
    have oα := oκ.mem hα
    obtain ⟨β, hβα, hsub⟩ := (mem_vRank_iff oα).mp hx
    have hβκ : β ∈ κ := oκ.mem_trans hα hβα
    have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (mem_succ.mpr (.inl hα)) x hx
    have hvβM : vRank β ∈ vRank (succ κ) := vRank_mem_vRank oκ.succ (mem_succ.mpr (.inl hβκ))
    have hpx_sub : app p x ⊆ vRank β := by
      have h1 := (ep.sub_iff hM hN hxM hvβM).mp hsub
      rwa [hvRank_fix β hβκ] at h1
    apply ext; intro z
    constructor
    · intro hz
      have hzβ : z ∈ vRank β := hpx_sub z hz
      have hzM : z ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (mem_succ.mpr (.inl hβκ)) z hzβ
      have hpz : app p z = z := ih β hβα z hzβ
      exact (ep.preserves hzM hxM).mpr (hpz.symm ▸ hz)
    · intro hz
      have hzβ : z ∈ vRank β := hsub z hz
      have hzM : z ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (mem_succ.mpr (.inl hβκ)) z hzβ
      have hpz : app p z = z := ih β hβα z hzβ
      exact hpz ▸ (ep.preserves hzM hxM).mp hz
  have hfix_all : ∀ x, x ∈ vRank κ → app p x = x := by
    intro x hx
    obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff oκ).mp hx
    exact hfix_vRank (succ α) (hκ_lim α hα) x ((mem_vRank_succ_iff (oκ.mem hα)).mpr hsub)
  -- 5. `ClosedRank κ`.
  have hnosurj_κ : ∀ x, x ∈ vRank κ → ∀ s, s ⊆ x → ∀ g, ¬ Onto g s κ := by
    intro x hx s hs g hg
    have hsV : s ∈ vRank κ := (vRank_limit_closed oκ hω_in_κ hκ_lim).2.2.2.2 hx hs
    have hsM : s ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) s hsV
    have hgM : g ∈ vRank (succ κ) := by
      refine (mem_vRank_succ_iff oκ).mpr fun z hz => ?_
      obtain ⟨u, hus, rfl⟩ := hg.1.mem.mp hz
      exact vRank_limit_op oκ hω_in_κ hκ_lim
        (trans_vRank oκ s hsV u hus) (ord_mem_vRank oκ (hg.1.app hus))
    have dOnto : UP IsLimVSucc (Ctx.nil V).more.more.more
        (fun _ i => Onto i.1.1.2 i.1.2 i.2) :=
      UP.isOnto hCT UT.last.old.old UT.last.old .last
    let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V :=
      fun i k => match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
    have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h3.elim
    obtain ⟨φ, hφ⟩ := dOnto.compile hn3
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more) ((((), g), s), κ) :=
      (((InM.nil _ ()).more hgM).more hsM).more hκM
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more)
        ((((), app p g), app p s), app p κ) :=
      (((InM.nil _ ()).more (ep.1.app hgM)).more (ep.1.app hsM)).more (ep.1.app hκM)
    have hsatM : φ.sat (vRank (succ κ)) (v3 ((((), g), s), κ)) :=
      (hφ _ hCκ _ hiM).mpr hg
    have hv3M : ∀ k, v3 ((((), g), s), κ) k ∈ vRank (succ κ) := fun k => match k with
      | ⟨0, _⟩ => hgM | ⟨1, _⟩ => hsM | ⟨2, _⟩ => hκM
    have hsatN := (ep.2 φ _ hv3M).mp hsatM
    have hfun : (fun k => app p (v3 ((((), g), s), κ) k)) =
        v3 ((((), app p g), app p s), app p κ) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hfun] at hsatN
    have hpg_onto : Onto (app p g) (app p s) (app p κ) := (hφ _ hCH _ hiN).mp hsatN
    rw [hfix_all s hsV, hpκ_eq] at hpg_onto
    obtain ⟨u, hus, hgu⟩ := hpg_onto.2 κ hκH
    have huV : u ∈ vRank κ := trans_vRank oκ s hsV u hus
    have hguV : app g u ∈ vRank κ := ord_mem_vRank oκ (hg.1.app hus)
    have hop_in : op u (app g u) ∈ g := hg.1.op_mem.mpr ⟨hus, rfl⟩
    have hop_V : op u (app g u) ∈ vRank κ := vRank_limit_op oκ hω_in_κ hκ_lim huV hguV
    have hop_M : op u (app g u) ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ hop_V
    have hop_pg : op u (app g u) ∈ app p g := by
      have h1 := (ep.preserves hop_M hgM).mp hop_in
      rwa [hfix_all _ hop_V] at h1
    have hval : app (app p g) u = app g u := ((hpg_onto.1.op_mem.mp hop_pg).2).symm
    rw [hval] at hgu
    exact mem_not_self κ (hgu ▸ hg.1.app hus)
  -- 6. Transfer `ClosedRank κ` to `ClosedRank H` via `UP.emb0`.
  have hnosurj_H : ∀ x, x ∈ vRank H → ∀ s, s ⊆ x → ∀ g, ¬ Onto g s H := by
    let P_closed : V → Prop := fun M =>
      ∀ θ, θ ∈ M → Ord θ → (∀ γ, γ ∈ M → Ord γ → γ ⊆ θ) →
      ∀ x, x ∈ M → (∃ y, y ∈ M ∧ x ∈ y) →
      ∀ s, s ∈ M → s ⊆ x → ∀ g, g ∈ M → ¬ Onto g s θ
    have dP : UP IsLimVSucc (Ctx.nil V) (fun M _ => P_closed M) :=
      .all (.imp (UP.ord hCT .last)
        (.imp (.all (.imp (UP.ord hCT .last) (UT.sub hCT .last UT.last.old)))
          (.all (.imp (.ex (.mem UT.last.old .last))
            (.all (.imp (UT.sub hCT .last UT.last.old)
              (.all (.neg (UP.isOnto hCT .last UT.last.old UT.last.old.old.old)))))))))
    have hPκ : P_closed (vRank (succ κ)) := by
      intro θ hθM oθ hmax x hxM hxV s _ hsx g _ hg
      have hθ_eq : θ = κ := by
        have h1 : θ ⊆ κ := by
          rcases mem_succ.mp (ord_of_mem_vRank oκ.succ oθ hθM) with h | rfl
          · exact oκ.mem_subset h
          · exact fun _ h => h
        have h2 : κ ⊆ θ := hmax κ hκM oκ
        exact ext fun z => ⟨h1 z, h2 z⟩
      subst hθ_eq
      exact hnosurj_κ x ((mem_vRank_of_limit_iff oκ hxM).mpr hxV) s hsx g hg
    have hPH : P_closed (vRank (succ H)) := (UP.emb0 dP hCκ hCH ep).mp hPκ
    intro x hxV s hsx g hg
    have hmaxH : ∀ γ, γ ∈ vRank (succ H) → Ord γ → γ ⊆ H := by
      intro γ hγM oγ
      rcases mem_succ.mp (ord_of_mem_vRank oH.succ oγ hγM) with h | rfl
      · exact oH.mem_subset h
      · exact fun _ h => h
    have hxM : x ∈ vRank (succ H) := vRank_mono_mem oH.succ (self_mem_succ H) x hxV
    have hsV : s ∈ vRank H := (vRank_limit_closed oH hH_ω hH_lim).2.2.2.2 hxV hsx
    have hsM : s ∈ vRank (succ H) := vRank_mono_mem oH.succ (self_mem_succ H) s hsV
    have hgM : g ∈ vRank (succ H) := by
      refine (mem_vRank_succ_iff oH).mpr fun z hz => ?_
      obtain ⟨u, hus, rfl⟩ := hg.1.mem.mp hz
      exact vRank_limit_op oH hH_ω hH_lim
        (trans_vRank oH s hsV u hus) (ord_mem_vRank oH (hg.1.app hus))
    exact hPH H hHM oH hmaxH x hxM ((mem_vRank_of_limit_iff oH hxM).mp hxV) s hsM hsx g hgM hg
  exact ⟨hpκ_eq, hκH, hfix_all, ⟨oκ, hω_in_κ, hκ_lim, hnosurj_κ⟩, ⟨oH, hH_ω, hH_lim, hnosurj_H⟩⟩

end
end Bk
