module
public import QuartetApprox.TreeWordBackboneWitness
public import QuartetApprox.TreeWordBackboneEdges
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

/-- Set-and-nodup form of the exact sorted-tuple/fixed-template witness. -/
theorem complete_of_clade (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) (B : Tree Nat) (unique : (labels B).Nodup) (all : clade B=A) :
    ∃ a : Fin b → Nat,StrictMono a ∧ (∀ i,a i<n) ∧ List.ofFn a=A.sort (·≤·) ∧
      List.ofFn a∈TreeWordEnumerate.tuples (List.replicate b n) ∧
      ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧
        rename (anchorLabel a) T=B ∧ clade (rename (anchorLabel a) T)=A :=
  complete n A card subset B (labels_perm_sort A B unique all)

end QuartetApprox.TreeWordBackbone
