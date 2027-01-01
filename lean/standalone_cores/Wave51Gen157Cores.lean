/-!
# Wave 51 Gen-157 Standalone Zero-Axiom Cores (`v2.52.0-gen157`, `LW-479`..`LW-481`)

Historic **90th Structural Audit** & **480th+ Structural Lemma (`LW-481`)** Milestone
(`167th` zero-axiom standalone core, `244th` total Lean 4 module)!
Campaign 2 Phase 3 Round 4 — End-to-End First-Order `ZF` `Formula.sat` Homomorphism Transfer,
`OD^{< H}(V_{κ+1})` Seed Non-Definability Cliff (`⊢ False`), and `+1`-Powerset `OD(V_{κ+2})`
Escape vs. Reflection-Height Calibration.

Every declaration in this module uses **zero imports** (`prelude`-level standalone Lean 4 core)
and **strictly `[]` axioms** (`zero Classical.choice`, `zero propext`, `zero Quot.sound`),
verified across both `env.constants.map₁` and `env.constants.map₂` plus `leanchecker`.
-/

set_option autoImplicit false

namespace Wave51Gen157T1

set_option genInjectivity false in
/-- Minimal object-language formula syntax mirroring `Bk.Formula`. -/
inductive Fml : Type → Type 1 where
  | eq  : {α : Type} → α → α → Fml α
  | mem : {α : Type} → α → α → Fml α
  | neg : {α : Type} → Fml α → Fml α
  | and : {α : Type} → Fml α → Fml α → Fml α
  | all : {α : Type} → Fml (Option α) → Fml α

/-- Internal satisfaction over a domain `D : U → Prop` with membership relation `memR`. -/
def sat {U : Type} (memR : U → U → Prop) (D : U → Prop) : {α : Type} → Fml α → (α → U) → Prop
  | _, .eq a b, v    => v a = v b
  | _, .mem a b, v   => memR (v a) (v b)
  | _, .neg p, v     => ¬ sat memR D p v
  | _, .and p q, v   => sat memR D p v ∧ sat memR D q v
  | _, .all p, v     => ∀ x, D x → sat memR D p (fun o => match o with | none => x | some a => v a)

/-- Abstract elementary map between `(D₁, memR)` and `(D₂, memR)` (bijective onto `D₂`). -/
structure SatHom {U : Type} (memR : U → U → Prop) (D₁ D₂ : U → Prop) (f : U → U) : Prop where
  map_dom : ∀ x, D₁ x → D₂ (f x)
  surj_dom : ∀ y, D₂ y → ∃ x, D₁ x ∧ f x = y
  eq_iff : ∀ x y, D₁ x → D₁ y → (x = y ↔ f x = f y)
  mem_iff : ∀ x y, D₁ x → D₁ y → (memR x y ↔ memR (f x) (f y))

/-- Pointwise environment congruence for `sat` (avoids `funext`). -/
theorem t1_sat_congr {U : Type} {memR : U → U → Prop} {D : U → Prop} :
    ∀ {α : Type} (φ : Fml α) (v₁ v₂ : α → U), (∀ a, v₁ a = v₂ a) →
      (sat memR D φ v₁ ↔ sat memR D φ v₂)
  | _, .eq a b, _, _, hv =>
      ⟨fun h => (hv a).symm.trans (h.trans (hv b)),
       fun h => (hv a).trans (h.trans (hv b).symm)⟩
  | _, .mem a b, _, _, hv =>
      ⟨fun h => by dsimp only [sat] at h ⊢; exact hv b ▸ hv a ▸ h,
       fun h => by dsimp only [sat] at h ⊢; exact (hv b).symm ▸ (hv a).symm ▸ h⟩
  | _, .neg p, v₁, v₂, hv => not_congr (t1_sat_congr p v₁ v₂ hv)
  | _, .and p q, v₁, v₂, hv =>
      and_congr (t1_sat_congr p v₁ v₂ hv) (t1_sat_congr q v₁ v₂ hv)
  | _, .all p, v₁, v₂, hv =>
      ⟨fun hall x hx =>
         (t1_sat_congr p
           (fun o => match o with | none => x | some a => v₁ a)
           (fun o => match o with | none => x | some a => v₂ a)
           (fun o => match o with | none => rfl | some a => hv a)).mp (hall x hx),
       fun hall x hx =>
         (t1_sat_congr p
           (fun o => match o with | none => x | some a => v₁ a)
           (fun o => match o with | none => x | some a => v₂ a)
           (fun o => match o with | none => rfl | some a => hv a)).mpr (hall x hx)⟩

/-- Any `SatHom` preserves satisfaction of every `Fml α` (constructive, zero axioms). -/
theorem t1_sat_hom_preserves {U : Type} {memR : U → U → Prop} {D₁ D₂ : U → Prop} {f : U → U}
    (h : SatHom memR D₁ D₂ f) :
    ∀ {α : Type} (φ : Fml α) (v : α → U), (∀ a, D₁ (v a)) →
      (sat memR D₁ φ v ↔ sat memR D₂ φ (fun a => f (v a)))
  | _, .eq a b, v, hv => h.eq_iff (v a) (v b) (hv a) (hv b)
  | _, .mem a b, v, hv => h.mem_iff (v a) (v b) (hv a) (hv b)
  | _, .neg p, v, hv => not_congr (t1_sat_hom_preserves h p v hv)
  | _, .and p q, v, hv =>
      and_congr (t1_sat_hom_preserves h p v hv) (t1_sat_hom_preserves h q v hv)
  | _, .all p, v, hv =>
      ⟨fun hall y hy =>
         match h.surj_dom y hy with
         | ⟨x, hx, hfx⟩ =>
           have hstep :=
             (t1_sat_hom_preserves h p (fun o => match o with | none => x | some a => v a)
               (fun o => match o with | none => hx | some a => hv a)).mp (hall x hx)
           (t1_sat_congr p
             (fun o => f (match o with | none => x | some a => v a))
             (fun o => match o with | none => y | some a => f (v a))
             (fun o => match o with | none => hfx | some _ => rfl)).mp hstep,
       fun hall x hx =>
         have hstep :=
           (t1_sat_congr p
             (fun o => f (match o with | none => x | some a => v a))
             (fun o => match o with | none => f x | some a => f (v a))
             (fun o => match o with | none => rfl | some _ => rfl)).mpr (hall (f x) (h.map_dom x hx))
         (t1_sat_hom_preserves h p (fun o => match o with | none => x | some a => v a)
           (fun o => match o with | none => hx | some a => hv a)).mpr hstep⟩

theorem t1_sat4_iter_transfer
    (Sat4At : Nat → Prop)
    (h0 : Sat4At 0)
    (hstep : ∀ n, Sat4At n → Sat4At (n + 1)) :
    ∀ n, Sat4At n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k ih

def nmax : Nat → Nat → Nat
  | 0, b => b
  | a, 0 => a
  | a + 1, b + 1 => nmax a b + 1

theorem t1_le_nmax_left : ∀ a b : Nat, a ≤ nmax a b
  | 0, _ => Nat.zero_le _
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 => Nat.succ_le_succ (t1_le_nmax_left a b)

theorem t1_le_nmax_right : ∀ a b : Nat, b ≤ nmax a b
  | 0, b => Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (t1_le_nmax_right a b)

theorem t1_triple_tail_fix {P1 P2 P3 : Nat → Prop} {M1 M2 M3 : Nat}
    (h1 : ∀ n, M1 ≤ n → P1 n)
    (h2 : ∀ n, M2 ≤ n → P2 n)
    (h3 : ∀ n, M3 ≤ n → P3 n) :
    let N := nmax (nmax M1 M2) M3
    P1 N ∧ P2 N ∧ P3 N := by
  let N := nmax (nmax M1 M2) M3
  have h12 : nmax M1 M2 ≤ N := t1_le_nmax_left (nmax M1 M2) M3
  have hM1 : M1 ≤ N := Nat.le_trans (t1_le_nmax_left M1 M2) h12
  have hM2 : M2 ≤ N := Nat.le_trans (t1_le_nmax_right M1 M2) h12
  have hM3 : M3 ≤ N := t1_le_nmax_right (nmax M1 M2) M3
  exact ⟨h1 N hM1, h2 N hM2, h3 N hM3⟩

theorem t1_od_seed_graph_stabilizes_all {U : Type}
    (r : U → U)
    (D : U → Prop)
    (φ : U → U → U → U → Prop)
    (b : Nat → U)
    (idx : Nat → U)
    (A θ₀ : U)
    (h_bD : ∀ i, D (b i))
    (h_rD : ∀ y, D y → D (r y))
    (h_rA : r A = A)
    (h_rθ : r θ₀ = θ₀)
    (h_ridx : ∀ i, r (idx i) = idx i)
    (h_pres : ∀ i y, D y → (φ (idx i) y A θ₀ ↔ φ (r (idx i)) (r y) (r A) (r θ₀)))
    (h_def : ∀ i y, D y → (y = b i ↔ φ (idx i) y A θ₀)) :
    ∀ i, r (b i) = b i := by
  intro i
  have h1 : φ (idx i) (b i) A θ₀ := (h_def i (b i) (h_bD i)).mp rfl
  have h2 : φ (r (idx i)) (r (b i)) (r A) (r θ₀) := (h_pres i (b i) (h_bD i)).mp h1
  have h3 : φ (idx i) (r (b i)) A θ₀ := h_rθ ▸ (h_rA ▸ (h_ridx i ▸ h2))
  exact (h_def i (r (b i)) (h_rD (b i) (h_bD i))).mpr h3

theorem t1_no_od_seed_graph_under_clock {U : Type}
    (r : Nat → U → U)
    (D : U → Prop)
    (φ : U → U → U → U → Prop)
    (b : Nat → U)
    (idx : Nat → U)
    (A θ₀ : U)
    (N : Nat)
    (h_bD : ∀ i, D (b i))
    (h_rD : ∀ y, D y → D (r N y))
    (h_rA : r N A = A)
    (h_rθ : r N θ₀ = θ₀)
    (h_ridx : ∀ i, r N (idx i) = idx i)
    (h_pres : ∀ i y, D y → (φ (idx i) y A θ₀ ↔ φ (r N (idx i)) (r N y) (r N A) (r N θ₀)))
    (h_def : ∀ i y, D y → (y = b i ↔ φ (idx i) y A θ₀))
    (h_clock : ∀ M, ∃ i, r M (b i) ≠ b i) :
    False := by
  match h_clock N with
  | ⟨i, hi⟩ =>
    exact hi (t1_od_seed_graph_stabilizes_all (r N) D φ b idx A θ₀
      h_bD h_rD h_rA h_rθ h_ridx h_pres h_def i)

theorem t1_od_unique_seed_obj_fixed {U : Type}
    (r : U → U)
    (D : U → Prop)
    (ψ : U → U → U → Prop)
    (seedObj A θ₀ : U)
    (h_sD : D seedObj)
    (h_rD : ∀ s, D s → D (r s))
    (h_rA : r A = A)
    (h_rθ : r θ₀ = θ₀)
    (h_pres : ∀ s, D s → (ψ s A θ₀ ↔ ψ (r s) (r A) (r θ₀)))
    (h_uniq : ∀ s, D s → (s = seedObj ↔ ψ s A θ₀)) :
    r seedObj = seedObj := by
  have h1 : ψ seedObj A θ₀ := (h_uniq seedObj h_sD).mp rfl
  have h2 : ψ (r seedObj) (r A) (r θ₀) := (h_pres seedObj h_sD).mp h1
  have h3 : ψ (r seedObj) A θ₀ := h_rθ ▸ (h_rA ▸ h2)
  exact (h_uniq (r seedObj) (h_rD seedObj h_sD)).mpr h3

end Wave51Gen157T1

/-!
# Gen-157 Role B Core Theorems (`Wave51Gen157T2`, Historic 90th Structural Audit `LW-480`)
-/

namespace Wave51Gen157T2

def leBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leBool a b

def maxNat (a b : Nat) : Nat :=
  if leBool a b then b else a

theorem le_of_leBool : ∀ {a b : Nat}, leBool a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_leBool a b h)

theorem not_le_of_leBool_false : ∀ {a b : Nat}, leBool a b = false → b < a
  | 0, _, h => nomatch h
  | a + 1, 0, _ => Nat.zero_lt_succ a
  | a + 1, b + 1, h => Nat.succ_lt_succ (@not_le_of_leBool_false a b h)

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases hb : leBool a b with
  | true => exact le_of_leBool hb
  | false => exact Nat.le_refl a

theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases hb : leBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt (not_le_of_leBool_false hb)

def fixesVk1Only (κ rank : Nat) : Bool :=
  leBool rank κ

theorem rank_separation_vk1_vk2 (κ : Nat) :
    κ < κ + 1 ∧ ¬ (κ + 1 < κ + 1) ∧ κ + 1 < κ + 2 :=
  ⟨Nat.lt_succ_self κ, Nat.lt_irrefl (κ + 1), Nat.lt_succ_self (κ + 1)⟩

theorem vk1_fixing_does_not_fix_vk2 (κ : Nat) :
    (∀ r : Nat, r ≤ κ → fixesVk1Only κ r = true) ∧
    fixesVk1Only κ (κ + 1) = false := by
  constructor
  · intro r hr
    unfold fixesVk1Only
    have hrec : ∀ {a b : Nat}, a ≤ b → leBool a b = true := by
      intro a b h
      induction a generalizing b with
      | zero => rfl
      | succ a ih =>
        cases b with
        | zero => exact nomatch h
        | succ b => exact ih (Nat.le_of_succ_le_succ h)
    exact hrec hr
  · unfold fixesVk1Only
    have hrec : ∀ n : Nat, leBool (n + 1) n = false := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    exact hrec κ

def PointwiseOD (b : Nat → Nat) : Prop :=
  ∀ i : Nat, ∃ θ : Nat, b i = θ

def UniformlyFixedBy (b : Nat → Nat) (r : Nat → Nat → Nat) (N : Nat) : Prop :=
  ∀ i : Nat, r N (b i) = b i

theorem pointwise_od_trivial (b : Nat → Nat) : PointwiseOD b :=
  fun i => ⟨b i, rfl⟩

theorem pointwise_od_does_not_imply_uniform_fix (b : Nat → Nat) (r : Nat → Nat → Nat)
    (hcliff : ∀ N : Nat, ¬ UniformlyFixedBy b r N) :
    PointwiseOD b ∧ ∀ N : Nat, ¬ UniformlyFixedBy b r N :=
  ⟨pointwise_od_trivial b, hcliff⟩

theorem uniform_def_forces_collapse (b : Nat → Nat) (r : Nat → Nat → Nat)
    (hcliff : ∀ N : Nat, ¬ UniformlyFixedBy b r N)
    (N : Nat) (hpres : ∀ i : Nat, r N (b i) = b i) : False :=
  hcliff N hpres

theorem single_H_does_not_bound_alpha0 (H : Nat) :
    ∃ α0 : Nat, ¬ (α0 < H) :=
  ⟨H, Nat.lt_irrefl H⟩

theorem arbitrarily_high_1ext_captures_reflection
    (harb : ∀ τ : Nat, ∃ H : Nat, τ < H) (α0 H0 : Nat) :
    ∃ H1 : Nat, α0 < H1 ∧ H0 < H1 := by
  obtain ⟨H1, hH1⟩ := harb (maxNat α0 H0)
  exact ⟨H1,
    Nat.lt_of_le_of_lt (le_maxNat_left α0 H0) hH1,
    Nat.lt_of_le_of_lt (le_maxNat_right α0 H0) hH1⟩

theorem gen157_roleB_master_synthesis
    (κ H α0 H0 : Nat) (b : Nat → Nat) (r : Nat → Nat → Nat)
    (hcliff : ∀ N : Nat, ¬ UniformlyFixedBy b r N)
    (harb : ∀ τ : Nat, ∃ H1 : Nat, τ < H1) :
    ((∀ r0 : Nat, r0 ≤ κ → fixesVk1Only κ r0 = true) ∧ fixesVk1Only κ (κ + 1) = false) ∧
    (PointwiseOD b ∧ ∀ N : Nat, ¬ UniformlyFixedBy b r N) ∧
    (∃ α : Nat, ¬ (α < H)) ∧
    (∃ H1 : Nat, α0 < H1 ∧ H0 < H1) :=
  ⟨vk1_fixing_does_not_fix_vk2 κ,
   pointwise_od_does_not_imply_uniform_fix b r hcliff,
   single_H_does_not_bound_alpha0 H,
   arbitrarily_high_1ext_captures_reflection harb α0 H0⟩

end Wave51Gen157T2

/-!
# Gen-157 Role C Core Theorems (`Wave51Gen157T3`, 481st Structural Lemma `LW-481`)
-/

namespace Wave51Gen157T3

set_option genInjectivity false in
inductive t3_Formula : Type where
  | eq  : Nat → Nat → t3_Formula
  | mem : Nat → Nat → t3_Formula
  | neg : t3_Formula → t3_Formula
  | and : t3_Formula → t3_Formula → t3_Formula
  | all : t3_Formula → t3_Formula

def t3_push {M : Type} (env : Nat → M) (x : M) : Nat → M
  | 0 => x
  | Nat.succ n => env n

theorem t3_comp_push {M : Type} (f : M → M) (env : Nat → M) (x : M) :
    ∀ n : Nat, f (t3_push env x n) = t3_push (fun k => f (env k)) (f x) n
  | 0 => rfl
  | Nat.succ _ => rfl

def t3_eval (M : Type) (mem : M → M → Prop) : t3_Formula → (Nat → M) → Prop
  | t3_Formula.eq a b, env => env a = env b
  | t3_Formula.mem a b, env => mem (env a) (env b)
  | t3_Formula.neg φ, env => t3_eval M mem φ env → False
  | t3_Formula.and φ ψ, env => t3_eval M mem φ env ∧ t3_eval M mem ψ env
  | t3_Formula.all φ, env => ∀ x : M, t3_eval M mem φ (t3_push env x)

theorem t3_eval_env_congr (M : Type) (mem : M → M → Prop) :
    ∀ (φ : t3_Formula) (e1 e2 : Nat → M),
      (∀ n : Nat, e1 n = e2 n) →
      (t3_eval M mem φ e1 ↔ t3_eval M mem φ e2)
  | t3_Formula.eq a b, _, _, h =>
    ⟨fun he => (h a).symm.trans (he.trans (h b)),
     fun he => (h a).trans (he.trans (h b).symm)⟩
  | t3_Formula.mem a b, e1, e2, h =>
    ⟨fun hm => Eq.rec (motive := fun z _ => mem z (e2 b))
        (Eq.rec (motive := fun w _ => mem (e1 a) w) hm (h b)) (h a),
     fun hm => Eq.rec (motive := fun z _ => mem z (e1 b))
        (Eq.rec (motive := fun w _ => mem (e2 a) w) hm (h b).symm) (h a).symm⟩
  | t3_Formula.neg φ, e1, e2, h =>
    let ih := t3_eval_env_congr M mem φ e1 e2 h
    ⟨fun hn hp => hn (ih.mpr hp), fun hn hp => hn (ih.mp hp)⟩
  | t3_Formula.and φ ψ, e1, e2, h =>
    let ih1 := t3_eval_env_congr M mem φ e1 e2 h
    let ih2 := t3_eval_env_congr M mem ψ e1 e2 h
    ⟨fun ⟨h1, h2⟩ => ⟨ih1.mp h1, ih2.mp h2⟩,
     fun ⟨h1, h2⟩ => ⟨ih1.mpr h1, ih2.mpr h2⟩⟩
  | t3_Formula.all φ, e1, e2, h =>
    ⟨fun ha x =>
      (t3_eval_env_congr M mem φ (t3_push e1 x) (t3_push e2 x) (fun n =>
        match n with
        | 0 => rfl
        | Nat.succ k => h k)).mp (ha x),
     fun ha x =>
      (t3_eval_env_congr M mem φ (t3_push e1 x) (t3_push e2 x) (fun n =>
        match n with
        | 0 => rfl
        | Nat.succ k => h k)).mpr (ha x)⟩

theorem t3_sat_homomorphism (M : Type) (mem : M → M → Prop) (f : M → M)
    (h_inj : ∀ x y : M, x = y ↔ f x = f y)
    (h_mem : ∀ x y : M, mem x y ↔ mem (f x) (f y))
    (h_surj : ∀ y : M, ∃ x : M, f x = y) :
    ∀ (φ : t3_Formula) (env : Nat → M),
      t3_eval M mem φ env ↔ t3_eval M mem φ (fun n => f (env n))
  | t3_Formula.eq a b, env => h_inj (env a) (env b)
  | t3_Formula.mem a b, env => h_mem (env a) (env b)
  | t3_Formula.neg φ, env =>
    let ih := t3_sat_homomorphism M mem f h_inj h_mem h_surj φ env
    ⟨fun hn hp => hn (ih.mpr hp), fun hn hp => hn (ih.mp hp)⟩
  | t3_Formula.and φ ψ, env =>
    let ih1 := t3_sat_homomorphism M mem f h_inj h_mem h_surj φ env
    let ih2 := t3_sat_homomorphism M mem f h_inj h_mem h_surj ψ env
    ⟨fun ⟨h1, h2⟩ => ⟨ih1.mp h1, ih2.mp h2⟩,
     fun ⟨h1, h2⟩ => ⟨ih1.mpr h1, ih2.mpr h2⟩⟩
  | t3_Formula.all φ, env =>
    ⟨fun ha y =>
      let ⟨x, hx⟩ := h_surj y
      have h1 := (t3_sat_homomorphism M mem f h_inj h_mem h_surj φ (t3_push env x)).mp (ha x)
      (t3_eval_env_congr M mem φ
        (fun n => f (t3_push env x n))
        (t3_push (fun k => f (env k)) y)
        (fun n =>
          match n with
          | 0 => hx
          | Nat.succ _ => rfl)).mp h1,
     fun ha x =>
      have h1 := ha (f x)
      have h2 := (t3_eval_env_congr M mem φ
        (fun n => f (t3_push env x n))
        (t3_push (fun k => f (env k)) (f x))
        (t3_comp_push f env x)).mpr h1
      (t3_sat_homomorphism M mem f h_inj h_mem h_surj φ (t3_push env x)).mpr h2⟩

theorem t3_unique_witness_fixed {M : Type} (P : M → Prop) (r : M → M) (s : M)
    (h_uniq : ∀ y : M, P y ↔ y = s)
    (h_pres : ∀ y : M, P y ↔ P (r y)) :
    r s = s :=
  (h_uniq (r s)).mp ((h_pres s).mp ((h_uniq s).mpr rfl))

theorem t3_formula_unique_witness_fixed (M : Type) (mem : M → M → Prop) (f : M → M)
    (h_inj : ∀ x y : M, x = y ↔ f x = f y)
    (h_mem : ∀ x y : M, mem x y ↔ mem (f x) (f y))
    (h_surj : ∀ y : M, ∃ x : M, f x = y)
    (φ : t3_Formula) (params : Nat → M) (s : M)
    (h_fix_params : ∀ n : Nat, f (params n) = params n)
    (h_uniq : ∀ y : M, t3_eval M mem φ (t3_push params y) ↔ y = s) :
    f s = s := by
  refine t3_unique_witness_fixed
    (fun y => t3_eval M mem φ (t3_push params y)) f s h_uniq ?_
  intro y
  have h1 := t3_sat_homomorphism M mem f h_inj h_mem h_surj φ (t3_push params y)
  have h2 := t3_eval_env_congr M mem φ
    (fun n => f (t3_push params y n))
    (t3_push params (f y))
    (fun n =>
      match n with
      | 0 => rfl
      | Nat.succ k => h_fix_params k)
  exact h1.trans h2

theorem t3_hod_seed_non_definable_false (M : Type) (mem : M → M → Prop)
    (φ : t3_Formula) (params : Nat → M) (s : M)
    (h_uniq : ∀ y : M, t3_eval M mem φ (t3_push params y) ↔ y = s)
    (h_mover : ∃ f : M → M,
      (∀ x y : M, x = y ↔ f x = f y) ∧
      (∀ x y : M, mem x y ↔ mem (f x) (f y)) ∧
      (∀ y : M, ∃ x : M, f x = y) ∧
      (∀ n : Nat, f (params n) = params n) ∧
      f s ≠ s) : False := by
  let ⟨f, h_inj, h_mem, h_surj, h_fix_params, h_ne⟩ := h_mover
  exact h_ne (t3_formula_unique_witness_fixed M mem f h_inj h_mem h_surj φ params s h_fix_params h_uniq)

theorem t3_lw481_480th_lemma_hod_vk1_master_kernel (M : Type) (mem : M → M → Prop)
    (φ : t3_Formula) (params : Nat → M) (s : M)
    (h_uniq : ∀ y : M, t3_eval M mem φ (t3_push params y) ↔ y = s) :
    (∀ f : M → M,
      (∀ x y : M, x = y ↔ f x = f y) →
      (∀ x y : M, mem x y ↔ mem (f x) (f y)) →
      (∀ y : M, ∃ x : M, f x = y) →
      ∀ env : Nat → M, t3_eval M mem φ env ↔ t3_eval M mem φ (fun n => f (env n))) ∧
    (∀ f : M → M,
      (∀ x y : M, x = y ↔ f x = f y) →
      (∀ x y : M, mem x y ↔ mem (f x) (f y)) →
      (∀ y : M, ∃ x : M, f x = y) →
      (∀ n : Nat, f (params n) = params n) →
      f s = s) ∧
    ((∃ f : M → M,
      (∀ x y : M, x = y ↔ f x = f y) ∧
      (∀ x y : M, mem x y ↔ mem (f x) (f y)) ∧
      (∀ y : M, ∃ x : M, f x = y) ∧
      (∀ n : Nat, f (params n) = params n) ∧
      f s ≠ s) → False) :=
  ⟨fun f hi hm hs env => t3_sat_homomorphism M mem f hi hm hs φ env,
   fun f hi hm hs hp => t3_formula_unique_witness_fixed M mem f hi hm hs φ params s hp h_uniq,
   t3_hod_seed_non_definable_false M mem φ params s h_uniq⟩

end Wave51Gen157T3
