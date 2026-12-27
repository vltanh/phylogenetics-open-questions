module
public import JointArms.Contract
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem bestChild (s : Finset I) (parent : X → Prop) (child : I → G → Prop)
    (lift : I → G → X) (cost : X → ℕ) (price : I → G → ℕ)
    (realize : ∀ i ∈ s, ∀ y, child i y → parent (lift i y) ∧ cost (lift i y) = price i y)
    (cover : ∀ x, parent x → ∃ i ∈ s, ∃ y, child i y ∧ price i y ≤ cost x)
    (out : I → Option G)
    (valid : ∀ i ∈ s, ∀ y, out i = some y → child i y)
    (least : ∀ i ∈ s, ∀ y, child i y → ∃ z, out i = some z ∧ price i z ≤ price i y) :
    ((∀ i ∈ s, out i = none) ↔ ¬∃ x, parent x) ∧
    ((∃ x, parent x) → ∃ i ∈ s, ∃ y, out i = some y ∧ parent (lift i y) ∧
      ∀ x, parent x → cost (lift i y) ≤ cost x) := by
  let candidates := s.filter fun i => (out i).isSome
  let value (i : I) := ((out i).map (price i)).getD 0
  have reach (x : X) (h : parent x) : ∃ i ∈ candidates, value i ≤ cost x := by
    obtain ⟨i,hi,y,hy,u⟩ := cover x h
    obtain ⟨z,hz,p⟩ := least i hi y hy
    exact ⟨i,mem_filter.mpr ⟨hi,by simp [hz]⟩,by simpa [value,hz] using p.trans u⟩
  constructor
  · constructor
    · rintro no ⟨x,hx⟩
      obtain ⟨i,hi,_⟩ := reach x hx
      obtain ⟨a,b⟩ := mem_filter.mp hi
      simp [no i a] at b
    intro no i hi
    cases e : out i with
    | none => rfl
    | some y => exact (no ⟨_,(realize i hi y (valid i hi y e)).1⟩).elim
  rintro ⟨x,hx⟩
  obtain ⟨j,hj,_⟩ := reach x hx
  obtain ⟨i,hi,lo⟩ := exists_min_image candidates value ⟨j,hj⟩
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp b
  obtain ⟨u,v⟩ := realize i a y (valid i a y hy)
  refine ⟨i,a,y,hy,u,?_⟩
  intro w hw
  obtain ⟨l,hl,h⟩ := reach w hw
  simpa [v,value,hy] using (lo l hl).trans h

theorem startingOrder [Fintype X] (components : X → I → G) (i : I)
    (K : ℕ) (valid : ∃ c : X → C, order univ c ≤ K ∧
      ∀ j, Refines c (fun x => components x j)) :
    order univ components ≤ K ∧ K - order univ components ≤ K - order univ (fun x => components x i) := by
  obtain ⟨c,hc,v⟩ := valid
  exact ⟨(monotone univ ((meet components).mpr v)).trans hc,
    Nat.sub_le_sub_left (degree univ components i) K⟩

end JointArms
