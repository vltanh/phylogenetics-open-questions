module
public import QuartetApprox.TreeWordTemplateMatching
@[expose] public section
namespace QuartetApprox.TreeWordTemplate

def predictedEdge {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat) (data : Profile) : Finset Nat :=
  ((edgeNames t).find? (fun e => matching anchor x t e data)).getD (clade t)

/-- Finite-template first-match search, including the literal root fallback,
is the original source predictor on the actual anchor labels. -/
theorem predictedEdge_correct {b : Nat} (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (x : Nat) (fresh : ∀ i,x≠anchor i) (t : Tree Nat) (valid : onLabels b t) (data : Profile) :
    predict data (rename (anchorLabel anchor) t) x=
      (predictedEdge anchor x t data).image (anchorLabel anchor) := by
  rw [predict_eq_find,edgeNames_rename,List.find?_map]
  have hc : (edgeNames t).find?
      (edgeMatches data (rename (anchorLabel anchor) t) x ∘ fun e => e.image (anchorLabel anchor))=
      (edgeNames t).find? (fun e => matching anchor x t e data) :=
    List.find?_congr (fun e he => matching_correct anchor ordered x fresh t valid e he data)
  rw [hc,clade_rename]
  unfold predictedEdge
  cases (edgeNames t).find? (fun e => matching anchor x t e data) <;> rfl

theorem predictedEdge_mem {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat) (data : Profile) :
    predictedEdge anchor x t data∈edgeNames t := by
  unfold predictedEdge
  cases h : (edgeNames t).find? (fun e => matching anchor x t e data) with
  | none => exact clade_mem_edgeNames t
  | some e => exact List.mem_of_find?_eq_some h

end QuartetApprox.TreeWordTemplate
