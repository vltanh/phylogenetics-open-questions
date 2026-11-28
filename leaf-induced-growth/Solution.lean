module
public import Growth.BaseCases
public import Growth.Limit
public import Growth.Deletions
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

/-- Finite bounds for omitting d leaves. The upper bound holds for every host
and one host at each n attains the lower bounds simultaneously for all d. -/
theorem sparse_deletion_bounds (n : ℕ) (hn : 3 ≤ n) :
    (∀ t : Tree, leaves t = n → ∀ d < n,
      (SampleSize.layer t (n-d)).card ≤ (((2*n-1)/3+d-1).choose d)) ∧
    ∃ t : Tree, leaves t = n ∧ ∀ d < n,
      2^d * ((n-3)/3).choose d ≤ (SampleSize.layer t (n-d)).card := by
  constructor
  · rintro t rfl d hd
    exact Deletions.deletion_upper t d (by omega) hd.le
  · obtain ⟨t,ht,h⟩ := Deletions.deletion_lower n hn
    exact ⟨t,ht,fun d _ => h d⟩

end LeafGrowth
