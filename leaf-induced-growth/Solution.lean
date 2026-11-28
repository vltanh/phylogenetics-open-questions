module
public import Growth.BaseCases
public import Growth.Limit
@[expose] public section
namespace LeafGrowth

/-- The exponential base for the maximum number of unlabelled nonempty
leaf-induced shapes in a single binary phylogeny. -/
theorem exact_growth :
    Filter.Tendsto (fun n : ℕ => (extremal n) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds ((65 : ℝ) ^ (1/10:ℝ))) := by
  apply growth_of_bound
  intro t ht
  exact count_of_valid (all_valid base_valid t ht firstRow first_mem)

end LeafGrowth
