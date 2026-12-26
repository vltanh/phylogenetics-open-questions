module
public import B1Count.Defs

public noncomputable section
namespace B1Count

private theorem split_leaves {n i : ℕ} (hi : i ∈ splits n) :
    1 ≤ i ∧ i ≤ n/2 := by
  classical
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1

@[expose] def counts (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | n+2 => ∑ i ∈ (splits (n+2)).attach,
      if 2*i.val=n+2 then (counts i.val+1).choose 2 else
        counts i.val * counts (n+2-i.val)
termination_by n
decreasing_by
  all_goals
    have hi := split_leaves i.property
    omega

theorem counts_table : countTable counts := by
  refine ⟨by rw [counts], ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [counts]
      exact Finset.sum_attach (splits (n+2))
        (fun i => if 2*i=n+2 then (counts i+1).choose 2 else counts i*counts (n+2-i))


theorem count_exists : ∃ g, countTable g := ⟨counts,counts_table⟩

end B1Count
