import CrossingCounts.Annotation

namespace CrossingCountsChallenge

open CrossingCounts.Tree

variable {α : Type*}

theorem retained_count (p : α → Bool) (t : CrossingCounts.Tree α) :
    t.retainedForks p + tally (t.someMarked p) = t.hits p := by
  exact CrossingCounts.Tree.retained_count p t

theorem full_count (p : α → Bool) (t : CrossingCounts.Tree α) :
    t.fullForks p + t.frontier p = t.hits p := by
  exact CrossingCounts.Tree.full_count p t

theorem external_count (p : α → Bool) (t : CrossingCounts.Tree α) :
    t.externalForks p + tally (t.someMarked p) = t.frontier p := by
  exact CrossingCounts.Tree.external_count p t

theorem entering_frontier (p : α → Bool) (t : CrossingCounts.Tree α) :
    t.enteringEdges p + tally (t.allMarked p) = t.frontier p := by
  exact CrossingCounts.Tree.entering_frontier p t

theorem loss_crossing_balance [DecidableEq α] (s g : CrossingCounts.Tree α)
    (hn : s.labels.Nodup) (ho : s.IsOrigin g) :
    s.lossCount g =
      (s.crossingCount g : ℤ) + s.duplicationCount g -
      ((g.leaves : ℤ) - s.represented g) + s.omitted g := by
  exact CrossingCounts.Tree.loss_crossing_balance s g hn ho

theorem mixed_terminal_total [DecidableEq α] (s g : CrossingCounts.Tree α)
    (hn : s.labels.Nodup) (hc : g.allMarked s.contains = true) :
    s.leafSum (fun a => g.retainedForks (fun b => decide (b = a))) +
      s.represented g = g.leaves := by
  exact CrossingCounts.Tree.mixed_terminal_total s g hn hc

theorem annotation_frontier_balance (annotations : List (CrossingCounts.Tree α × (CrossingCounts.Tree α → Bool))) :
    let cuts := annotations.map fun (s, mixed) => s.annotation mixed
    annotationFrontiers cuts false + annotationFrontiers cuts true =
      annotationForks cuts + annotations.length := by
  exact CrossingCounts.Tree.annotation_frontier_balance annotations

end CrossingCountsChallenge
