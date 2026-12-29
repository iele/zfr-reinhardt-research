import Omega

/-!
# A transitive set containing a given parameter

This construction iterates union on the singleton through the natural
numbers of the model. No global hierarchy predicate is needed.
-/

set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

def hull (a : V) : V :=
  un (repl (omega V) (app (omegaRec (up a a) un)))

theorem hull_df {Γ : Ctx V} {a : Γ.I → V} (da : DT Γ a) :
    DT Γ (fun i => hull (a i)) := by
  unfold hull
  definable

theorem mem_hull {x a : V} :
    x ∈ hull a ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec (up a a) un) n := by
  have df : T₁ (app (omegaRec (up a a) un)) := by definable
  unfold hull
  rw [mem_un]
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨n,hn,rfl⟩ := (mem_repl df).mp hy
    exact ⟨n,hn,hxy⟩
  · rintro ⟨n,hn,hx⟩
    exact ⟨_,(mem_repl df).mpr ⟨n,hn,rfl⟩,hx⟩

theorem mem_own_hull (a : V) : a ∈ hull a := by
  refine mem_hull.mpr ⟨∅,empty_mem_omega,?_⟩
  rw [omegaRec_zero (by definable)]
  exact mem_up.mpr (.inl rfl)

theorem trans_hull (a : V) : TransSet (hull a) := by
  intro y hy z hz
  obtain ⟨n,hn,hy⟩ := mem_hull.mp hy
  refine mem_hull.mpr ⟨succ n,succ_mem_omega hn,?_⟩
  rw [omegaRec_succ (by definable) hn]
  exact mem_un.mpr ⟨y,hy,hz⟩

theorem exists_transSet (a : V) : ∃ A : V, TransSet A ∧ a ∈ A :=
  ⟨hull a, trans_hull a, mem_own_hull a⟩

theorem hull_minimal {a A : V} (hA : TransSet A) (ha : a ∈ A) : hull a ⊆ A := by
  have step : ∀ n, n ∈ omega V → app (omegaRec (up a a) un) n ⊆ A := by
    apply omega_induction (fun n => app (omegaRec (up a a) un) n ⊆ A) (by definable)
    · rw [omegaRec_zero (by definable)]
      intro x hx
      have h : x = a := (mem_up.mp hx).elim id id
      exact h.symm ▸ ha
    · intro n hn ih
      rw [omegaRec_succ (by definable) hn]
      intro y hy
      obtain ⟨x,hx,hyx⟩ := mem_un.mp hy
      exact hA x (ih x hx) y hyx
  intro x hx
  obtain ⟨n,hn,hm⟩ := mem_hull.mp hx
  exact step n hn x hm

end

end Bk
