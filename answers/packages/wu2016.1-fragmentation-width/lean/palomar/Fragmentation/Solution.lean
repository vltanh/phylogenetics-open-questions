import Fragmentation.StateBound

open scoped BigOperators

namespace FragmentationChallenge

open Fragmentation

theorem first_event_size {t u : Shape} (hu : u ∈ t.next) :
    u.size + 1 = t.size := by
  exact Fragmentation.Shape.next_size hu

theorem first_event_history (t : Shape) (ht : t ≠ .tip) :
    (t.next.map Shape.hist).sum = t.hist := by
  exact Fragmentation.Shape.hist_next t ht

theorem finite_history_transfer (d : ℕ) (f : Counts → ℝ) :
    fineIter d (lift f) = lift (coarseIter d f) := by
  exact Fragmentation.finite_history_transfer d f

theorem branch_transfer (N : ℕ) (c : Counts → ℕ → ℝ) (f : Counts → ℝ) :
    fineBranch N c (lift f) = lift (coarseBranch N c f) := by
  exact Fragmentation.branch_transfer N c f

theorem assembly_counts (plan : AssemblyPlan) (F : Forest) :
    counts (assemble plan F) = assembleCounts plan (counts F) := by
  exact Fragmentation.counts_assemble plan F

theorem assembly_weight (plan : AssemblyPlan) (F : Forest) :
    weight (assemble plan F) = assemblyFactor plan (counts F) * weight F := by
  exact Fragmentation.assembly_weight plan F

theorem exact_compression (P : Program) (f : Counts → ℝ) :
    fineEval P (lift f) = compressedEval P f := by
  exact Fragmentation.exact_compression P f

theorem likelihood_exact (P : Program) :
    fineEval P completed = compressedEval P completedCounts := by
  exact Fragmentation.likelihood_exact P

open scoped Classical in
theorem state_count {ι : Type*} [Fintype ι] (capacity : ι → ℕ) :
    Fintype.card (CountState capacity) = volume capacity := by
  exact Fragmentation.state_count capacity

theorem volume_le_active_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (capacity : ι → ℕ) (n : ℕ) (hpos : ∀ i, 0 < capacity i)
    (hbound : ∀ i, capacity i ≤ n) :
    volume capacity ≤ n ^ (active capacity).card := by
  exact Fragmentation.volume_le_active_power capacity n hpos hbound

theorem history_weight_unique (w : Shape → ℝ) (hbase : w .tip = 1)
    (hstep : ∀ t : Shape, t ≠ .tip → sumR t.next w = w t) (t : Shape) :
    w t = (t.hist : ℝ) := by
  exact Fragmentation.history_weight_unique w hbase hstep t

end FragmentationChallenge
