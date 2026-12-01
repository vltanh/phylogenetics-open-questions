module
public import QuartetApprox.TreeWordBackboneData
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

/-- The same ordered binary shape with each actual anchor replaced by its
position in the sorted anchor list. -/
def template (A : Finset Nat) (B : Tree Nat) : Tree Nat := rename (compress A) B

theorem template_valid (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) : onLabels b (template A B) := by
  change (labels (rename (compress A) B)).Perm (List.range b)
  rw [labels_rename]
  have h := valid.map (compress A)
  rw [compress_sort A card] at h
  exact h

theorem template_rename (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) :
    rename (anchorLabel (anchor A card)) (template A B)=B := by
  rw [template,rename_comp]
  apply rename_fixed
  intro x hx
  apply expand_compress A card x
  simpa only [Finset.mem_sort] using valid.mem_iff.mp hx

theorem template_mem (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) : template A B∈backboneTrees (List.range b) b := by
  have ht := template_valid A card B valid
  apply mem_backboneTrees (List.range b) b _
  · simpa using ht.length_eq
  · intro x hx
    exact ht.mem_iff.mp hx

theorem labels_perm_sort (A : Finset Nat) (B : Tree Nat) (unique : (labels B).Nodup)
    (all : clade B=A) : (labels B).Perm (A.sort (·≤·)) := by
  apply (List.perm_ext_iff_of_nodup unique (Finset.sort_nodup _ _)).mpr
  intro x
  simpa only [Finset.mem_sort,← mem_clade,all]

/-- Completeness of the fixed finite template family for every actual
b-anchor backbone, preserving the exact ordered binary tree after renaming. -/
theorem fixed_template (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) :
    ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧ rename (anchorLabel (anchor A card)) T=B :=
  ⟨template A B,template_mem A card B valid,template_valid A card B valid,template_rename A card B valid⟩

theorem fixed_template_of_clade (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (unique : (labels B).Nodup) (all : clade B=A) :
    ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧ rename (anchorLabel (anchor A card)) T=B :=
  fixed_template A card B (labels_perm_sort A B unique all)

theorem template_edges (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) :
    edgeNames B=(edgeNames (template A B)).map (fun e => e.image (anchorLabel (anchor A card))) := by
  calc
    edgeNames B=edgeNames (rename (anchorLabel (anchor A card)) (template A B)) :=
      congrArg edgeNames (template_rename A card B valid).symm
    _ = _ := edgeNames_rename _ _

theorem template_edge_witness (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) (e : Finset Nat) (he : e∈edgeNames B) :
    ∃ f∈edgeNames (template A B), f.image (anchorLabel (anchor A card))=e := by
  rw [template_edges A card B valid,List.mem_map] at he
  exact he

end QuartetApprox.TreeWordBackbone
