import MdcTriplets.Results

namespace MdcTripletsChallenge
open MdcKernel MdcTriplets

variable {Taxon : Type*} [DecidableEq Taxon]

theorem complete_restriction (s : MdcKernel.Tree Taxon) (valid : Valid s) (sample : Finset Taxon)
    (inside : sample ⊆ leaves s) (nonempty : sample.Nonempty) :
    ∃ t, restrict sample s = some t ∧ Valid t ∧ leaves t = sample :=
  MdcTriplets.complete_restriction s valid sample inside nonempty

theorem triplet_proper_pair (s : MdcKernel.Tree Taxon) (valid : Valid s) (three : (leaves s).card = 3) :
    (properPairs s).card = 1 :=
  MdcTriplets.triplet_proper_pair s valid three

theorem complete_triplet_cost (g s : MdcKernel.Tree Taxon) (vg : Valid g) (vs : Valid s)
    (same : leaves s = leaves g) (three : (leaves s).card = 3) :
    dc g s = if clades s = clades g then 0 else 1 :=
  MdcTriplets.complete_triplet_cost g s vg vs same three

theorem induced_triplet_cost (g s : MdcKernel.Tree Taxon) (vg : Valid g) (vs : Valid s)
    (sub : leaves g ⊆ leaves s) (three : (leaves g).card = 3) :
    inducedCost g s = tripletPenalty g s :=
  MdcTriplets.induced_triplet_cost g s vg vs sub three

theorem exact_total (genes : List (MdcKernel.Tree Taxon)) (s : MdcKernel.Tree Taxon) (vs : Valid s)
    (profile : ∀ g ∈ genes, Valid g ∧ leaves g ⊆ leaves s ∧ (leaves g).card = 3) :
    sparseCost genes s = totalInconsistency genes s :=
  MdcTriplets.exact_total genes s vs profile

end MdcTripletsChallenge
