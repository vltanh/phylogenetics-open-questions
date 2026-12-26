import SupportedQuartets.Defs

open scoped BigOperators

namespace SupportedQuartets

variable {S : Type} [DecidableEq S]

structure ChildSide (S : Type) where
  species : Finset S
  firstMarkedSubtrees : Finset (Finset S)

def SharesPiece (X : ChildSide S) (p : Finset S) : Prop :=
  ∃ piece ∈ X.firstMarkedSubtrees, p ⊆ piece

def signature (X : ChildSide S) (s : S) : Finset (Finset S) :=
  X.firstMarkedSubtrees.filter (fun piece => s ∈ piece)

def pairsIn (A B : Finset S) : Finset (Finset S) :=
  ((A ×ˢ B).image (fun xy => ({xy.1, xy.2} : Finset S))).filter
    (fun p => p.card = 2)

def colorSpecies (X : ChildSide S) (P : Fin 3 → Finset S) (i : Fin 3) : Finset S :=
  X.species ∩ P i

noncomputable def supportedColorPairs (X : ChildSide S) (P : Fin 3 → Finset S)
    (i j : Fin 3) : Finset (Finset S) := by
  classical
  exact (pairsIn (colorSpecies X P i) (colorSpecies X P j)).filter (SharesPiece X)

noncomputable def balancedAt (L R : ChildSide S) (P : Fin 3 → Finset S)
    (i j k : Fin 3) : ℕ := by
  classical
  exact ((pairsIn (colorSpecies L P i) (colorSpecies L P i) ×ˢ
      pairsIn (colorSpecies R P j) (colorSpecies R P k)).filter
        (fun pq => SharesPiece L pq.1 ∨ SharesPiece R pq.2)).card

noncomputable def unbalancedAt (L R : ChildSide S) (outside : Finset S)
    (P : Fin 3 → Finset S) (i j k : Fin 3) : ℕ :=
  ((supportedColorPairs L P i i) ×ˢ
      (colorSpecies R P j ×ˢ (outside ∩ P k))).card

def otherColors (i : Fin 3) : Fin 3 × Fin 3 :=
  if i = 0 then (1, 2) else if i = 1 then (0, 2) else (0, 1)

noncomputable def implicitAnchorWeight (L R : ChildSide S) (outside : Finset S)
    (P : Fin 3 → Finset S) : ℕ :=
  ∑ i : Fin 3,
    let (j,k) := otherColors i
    let left := (supportedColorPairs L P i i).card
    let right := (supportedColorPairs R P i i).card
    let l (b : Fin 3) := (colorSpecies L P b).card
    let r (b : Fin 3) := (colorSpecies R P b).card
    let o (b : Fin 3) := (outside ∩ P b).card
    left*r j*r k + (Nat.choose (l i) 2-left)*(supportedColorPairs R P j k).card +
      left*(r j*o k+r k*o j) + right*(l j*o k+l k*o j)

noncomputable def explicitAnchorWeight (L R : ChildSide S) (outside : Finset S)
    (P : Fin 3 → Finset S) : ℕ :=
  ∑ i : Fin 3,
    let (j,k) := otherColors i
    balancedAt L R P i j k +
      unbalancedAt L R outside P i j k + unbalancedAt L R outside P i k j +
      unbalancedAt R L outside P i j k + unbalancedAt R L outside P i k j

end SupportedQuartets
