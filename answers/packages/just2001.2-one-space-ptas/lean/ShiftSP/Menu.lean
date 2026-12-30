module
public import ShiftSP.Alignment
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J]

variable [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K)

omit [Fintype J] in
theorem observed (a : X) (y z : I → X) (l : List I)
    (agree : ∀ i ∈ l, y i = z i) :
    est (field D a y) l = est (field D a z) l := by
  have t : ∀ k, draw (field D a y) l k = draw (field D a z) l k := by
    intro k
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [draw,draw,ih (fun j hj => agree j (by simp [hj]))]
      simp [field,agree i (by simp)]
  funext k
  simp only [est,t]

include h in
theorem menu [Nonempty I] (eps : ℝ) (he : 0 < eps)
    (m : ℕ) (hm : 0 < m) (size : 256*K ≤ m*eps^2) (allowed : I → X → Prop)
    (y : I → X) (hy : ∀ i, allowed i (y i)) :
    ∃ a, (∃ j, allowed j a) ∧ ∃ l : List I, l.length = m ∧
      ∀ z : I → X, (∀ i ∈ l, z i = y i) → ∀ x : I → X,
      (∀ i u, allowed i u → localCost D a (est (field D a z) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D a (est (field D a z) l) (eps*(Fintype.card I : ℝ)/32) x i u) →
      score D x ≤ (1+eps)*score D y := by
  obtain ⟨j,l,len,t⟩ := approx D K h eps he m hm size y
  refine ⟨y j,⟨j,hy j⟩,l,len,?_⟩
  intro z agree x best
  rw [observed D _ z y l agree] at best
  exact t x (fun i => best i (y i) (hy i))

end ShiftSP
