module
public import QuartetApprox.TreeWordBackboneCompression
public import QuartetApprox.TreeWordTemplateIndex
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

theorem template_edge_count (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) : (edgeNames (template A B)).length=2*b-1 := by
  rw [edgeNames_length]
  have h := (template_valid A card B valid).length_eq
  simpa only [List.length_range] using congrArg (fun k => 2*k-1) h

/-- Each actual source edge is represented by a bounded template edge ID,
with exactly its original clade after actual-anchor renaming. -/
theorem template_edge_index (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) (e : Finset Nat) (he : e∈edgeNames B) :
    ∃ i : Fin (edgeNames (template A B)).length,i.val<2*b-1 ∧
      (edgeAt (template A B) i).image (anchorLabel (anchor A card))=e := by
  obtain ⟨f,hf,heq⟩ := template_edge_witness A card B valid e he
  obtain ⟨i,hi,hget⟩ := List.getElem_of_mem hf
  refine ⟨⟨i,hi⟩,?_,?_⟩
  · simpa only [template_edge_count A card B valid] using hi
  · simpa only [edgeAt,hget] using heq

end QuartetApprox.TreeWordBackbone
