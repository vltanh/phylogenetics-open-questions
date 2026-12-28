module

public import CoopVerify.Witness

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

def splitGaps : Fin 12 → ℕ × ℕ :=
  ![(0, 5), (0, 7), (1, 3), (1, 4), (1, 5), (2, 4),
    (2, 5), (2, 6), (3, 6), (3, 7), (5, 7), (5, 8)]

def splitWeights : Fin 12 → ℕ := ![3, 11, 11, 1, 6, 5, 6, 1, 5, 6, 1, 6]

def originalSide (i : Fin 12) (x : Fin 9) : Bool :=
  decide ((splitGaps i).1 < x.val ∧ x.val ≤ (splitGaps i).2)

def splitMetric (x y : Fin 9) : ℕ :=
  ∑ i, if originalSide i x ≠ originalSide i y then splitWeights i else 0


structure IntegralEdge where
  left : Vertex
  right : Vertex
  weight : ℕ

abbrev IntegralGraph := List IntegralEdge

def realize (G : IntegralGraph) : Graph := G.map fun e => ⟨e.left,e.right,e.weight⟩

def model : IntegralGraph :=
  ((cyclePairs (List.range 10)).zip
      ([14, 6, 12, 12, 22, 6, 22, 6, 18, 6] : List ℕ)).map
      (fun ((x, y), w) => ⟨x, y, w⟩) ++ [⟨1, 8, 16⟩, ⟨2, 6, 18⟩]

def edgeAvailable (G : IntegralGraph) (x y w : ℕ) : Bool :=
  G.any fun e => decide (e.weight = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x)))

def walkCertificate (G : IntegralGraph) (x y w : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (x = y ∧ w = 0)
  | (z, edgeWeight) :: rest =>
    edgeAvailable G x z edgeWeight && decide (edgeWeight ≤ w) &&
      walkCertificate G z y (w - edgeWeight) rest

def potential (values : List ℕ) (x : ℕ) : ℕ := values[x]?.getD 0

def feasiblePotential (G : IntegralGraph) (values : List ℕ) : Bool :=
  G.all fun e => decide
    (potential values e.right ≤ potential values e.left + e.weight ∧
     potential values e.left ≤ potential values e.right + e.weight)

def distanceCertificate (G : IntegralGraph) (values : List ℕ) (x y w : ℕ)
    (path : List (ℕ × ℕ)) : Bool :=
  walkCertificate G x y w path && feasiblePotential G values &&
    decide (potential values x = 0 ∧ potential values y = w)

end
end CoopVerify
