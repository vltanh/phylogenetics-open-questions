module
public import Suppression

@[expose] public section
namespace Macaron
open NetworkDistances Finset

/-- With integer endpoint offsets bounded by h, every period above 2h
allows exact decoding of a run count after subtracting the base length. -/
theorem spacing_decode (s h t l r : ℕ) (period : 2*h < s) (hl : l≤h) (hr : r≤h) :
    (s*t+l+r)/s = t := by
  rw [show s*t+l+r=l+r+t*s by ring,Nat.add_mul_div_right _ _ (by omega : 0<s),
    Nat.div_eq_of_lt (by omega : l+r<s), Nat.zero_add]

def fromEdges {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ ((x,y)∈es ∨ (y,x)∈es)
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

def thetaEdges : List (Fin 14 × Fin 14) :=
  [(0,6),(1,7),(2,11),(3,12),(8,13),
   (4,5),(4,8),(8,5),(4,6),(6,7),(7,5),
   (9,10),(9,13),(13,10),(9,11),(11,12),(12,10)]

def cycleEdges : List (Fin 12 × Fin 12) :=
  [(0,4),(1,5),(2,7),(3,8),(4,5),(5,6),(6,4),(7,8),(8,9),(9,7),(6,10),(10,11),(11,9)]

def thetaPair := fromEdges thetaEdges
def cyclePair := fromEdges cycleEdges

instance : DecidableRel thetaPair.Adj := by unfold thetaPair fromEdges;infer_instance
instance : DecidableRel cyclePair.Adj := by unfold cyclePair fromEdges;infer_instance

def fourMatrix (i j : Fin 4) := if i=j then 0 else if i.val/2=j.val/2 then 3 else 7

def small (n : ℕ) (A : Finset ℕ) := n∈A ∧ ∀ x∈A,n≤x
instance (n : ℕ) (A : Finset ℕ) : Decidable (small n A) := by unfold small;infer_instance

/-- A spacing of two allows two different reduced cores to produce the
same actual distance matrix by using bridge lengths one and three. -/
theorem period_two_collision (i j : Fin 4) :
    Extreme .low (spectrum thetaPair (i.castLE (by decide)) (j.castLE (by decide))) (fourMatrix i j) ∧
    Extreme .low (spectrum cyclePair (i.castLE (by decide)) (j.castLE (by decide))) (fourMatrix i j) := by
  have table : ∀ a b : Fin 4,
      small (fourMatrix a b) (lengths thetaPair 13 univ (a.castLE (by decide)) (b.castLE (by decide))) ∧
      small (fourMatrix a b) (lengths cyclePair 11 univ (a.castLE (by decide)) (b.castLE (by decide))) := by
    decide +kernel
  rw [enumerate_spectrum,enumerate_spectrum]
  exact table i j

end Macaron
