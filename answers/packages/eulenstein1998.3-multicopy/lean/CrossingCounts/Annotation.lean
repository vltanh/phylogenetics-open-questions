import CrossingCounts.Balance

namespace CrossingCounts.Tree

private lemma cut_balance (cut : Tree Bool) :
    cut.hits (· == false) + cut.hits (· == true) =
      cut.countForks (fun _ _ => true) + 1 := by
  induction cut with
  | leaf a => cases a <;> rfl
  | fork l r ihl ihr =>
    simp only [hits_fork, countForks, tally, if_true]
    omega

private theorem cut_forest_balance (cuts : List (Tree Bool)) :
    annotationFrontiers cuts false + annotationFrontiers cuts true =
      annotationForks cuts + cuts.length := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih =>
    simp only [annotationFrontiers, annotationForks, List.map_cons,
      List.sum_cons, List.length_cons] at ih ⊢
    have h := cut_balance cut
    omega

/-- Across duplication annotations, maximal nonmixed clades and mixed leaves
partition the cut-tree frontiers. Each annotation contributes one more
frontier vertex than mixed internal vertices. -/
theorem annotation_frontier_balance {α : Type*}
    (annotations : List (Tree α × (Tree α → Bool))) :
    let cuts := annotations.map fun (s, mixed) => s.annotation mixed
    annotationFrontiers cuts false + annotationFrontiers cuts true =
      annotationForks cuts + annotations.length := by
  simpa only [List.length_map] using cut_forest_balance
    (annotations.map fun (s, mixed) => s.annotation mixed)

end CrossingCounts.Tree
