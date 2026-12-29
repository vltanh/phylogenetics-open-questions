module

public import MissingSeparators.Covers

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

def hub {n : ℕ} (side : Bool) : Vertex n :=
  if side then (Column.target,false) else (Column.source,false)

theorem link_side {x : Vertex n} (mem : x ∈ cut g) (out : x ∉ cut f) :
    Avoid piAdj (cut f) x (hub (side x)) := by
  rcases x with ⟨c,b⟩
  have e : b = false := mem.1
  subst b
  cases c with
  | source | target => simp [cut,chosen] at mem
  | left i =>
    exact .step (v := (Column.source,false)) out ((piAdj_iff _ _).mpr trivial)
      (.here (by simp [cut,chosen]))
  | right i =>
    exact .step (v := (Column.target,false)) out ((piAdj_iff _ _).mpr trivial)
      (.here (by simp [cut,chosen]))

theorem different_bit {x : Vertex n} (mem : x ∈ cut g) (out : x ∉ cut f) :
    ∃ i, f i = !(side x) ∧ g i = side x := by
  rcases x with ⟨c,b⟩
  have e : b = false := mem.1
  subst b
  cases c with
  | source | target => simp [cut,chosen] at mem
  | left i =>
    simp only [mem_cut_left] at mem out
    exact ⟨i,Bool.eq_true_of_not_eq_false out,mem⟩
  | right i =>
    simp only [mem_cut_right] at mem out
    exact ⟨i,Bool.eq_false_iff.mpr out,mem⟩

/-- `lem:cross` Two choices cross exactly when their bits differ in both directions. -/
theorem cross_iff (f g : Fin n → Bool) :
    Cross piAdj (cut f) (cut g) ↔ opposed f g := by
  constructor
  · rintro ⟨x,hx,y,hy,a,b,d⟩
    have ne : side x ≠ side y := by
      intro e
      have u := link_side hx a
      rw [e] at u
      exact d (u.trans ((link_side hy b).reverse piAdj_symmetric))
    obtain ⟨i,p,q⟩ := different_bit hx a
    obtain ⟨j,r,s⟩ := different_bit hy b
    cases u : side x <;> cases v : side y <;> simp [u,v] at ne p q r s
    · exact ⟨⟨i,p,q⟩,j,r,s⟩
    · exact ⟨⟨j,r,s⟩,i,p,q⟩
  · rintro ⟨⟨i,p,q⟩,j,r,s⟩
    refine ⟨(Column.left i,false),by simp [q],(Column.right j,false),by simp [s],
      by simp [p],by simp [r],fun k => ?_⟩
    have hit : ∀ i, (Column.left i,false) ∈ cut f ∨ (Column.right i,false) ∈ cut f := by
      intro i
      cases e : f i <;> simp [e]
    have d := k.invariant side (side_preserved _ hit)
    cases d

end MissingSeparators
