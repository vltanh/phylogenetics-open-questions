import MdcKernel.Trees

namespace MdcTriplets
open MdcKernel

variable {Taxon : Type*} [DecidableEq Taxon]

def restrict (sample : Finset Taxon) : MdcKernel.Tree Taxon → Option (MdcKernel.Tree Taxon)
  | .leaf x => if x ∈ sample then some (.leaf x) else none
  | .node l r =>
    match restrict sample l, restrict sample r with
    | some a, some b => some (.node a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none

def inducedCost (g s : MdcKernel.Tree Taxon) : ℕ :=
  ((restrict (leaves g) s).map (dc g)).getD 0

def tripletPenalty (g s : MdcKernel.Tree Taxon) : ℕ :=
  ((restrict (leaves g) s).map (fun r => if clades r = clades g then 0 else 1)).getD 0

def sparseCost (genes : List (MdcKernel.Tree Taxon)) (s : MdcKernel.Tree Taxon) : ℕ :=
  (genes.map (fun g => inducedCost g s)).sum

def totalInconsistency (genes : List (MdcKernel.Tree Taxon)) (s : MdcKernel.Tree Taxon) : ℕ :=
  (genes.map (fun g => tripletPenalty g s)).sum

def properPairs (s : MdcKernel.Tree Taxon) : Finset (Finset Taxon) :=
  (clades s).filter (fun block => block.card = 2)

end MdcTriplets
