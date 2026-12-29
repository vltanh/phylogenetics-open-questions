module

public import PairwiseBlob.JCDefs

@[expose] public section

namespace PairwiseBlob

def slot : Fin 4 → Fin 4 → Fin 6 :=
  ![![0,0,1,2], ![0,0,3,4], ![1,3,0,5], ![2,4,5,0]]

def rearrange (L : Six) (i j m n : Fin 4) : Six :=
  ![L (slot i j), L (slot i m), L (slot i n), L (slot j m), L (slot j n), L (slot m n)]

def distinct (i j m n : Fin 4) :=
  i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n ∧ m ≠ n

def cycleFit (L : Six) :=
  ∃ x y z w γ A B C D, interior x ∧ interior y ∧ interior z ∧ interior w ∧
    interior γ ∧ interior A ∧ interior B ∧ interior C ∧ interior D ∧
    cycleKernel x y z w γ A B C D = L

/-- Evaluate the criterion after choosing i opposite the hybrid n. -/
noncomputable def orderCriterion (k f g a b c d : ℝ) (i j m n : Fin 4) :=
  i.val+n.val = 3 ∧ k < f*g ∧
    (if i = 0 ∨ i = 3 then
      fixedCriterion k (if j = 1 then f else g) (if m = 1 then f else g)
        (if i = 0 then a else d) (if j = 1 then b else c)
        (if m = 1 then b else c) (if n = 0 then a else d)
    else
      let u := shapeU k (f*g)
      fixedCriterion 1 u u (if i = 1 then b*f/u else c*g/u)
        (if j = 0 then a else d) (if m = 0 then a else d)
        (if n = 1 then b*f/u else c*g/u))

end PairwiseBlob
