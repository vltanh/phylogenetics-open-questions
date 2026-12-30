module

public import WickedForests.Maximum

set_option autoImplicit false

@[expose] public noncomputable section

namespace WickedForests
open Grid

theorem Proofs.row_count (t : Tree) (gs : List Tree) :
    0 < rowCount t gs ↔ Beats t gs := by
  rw [Proofs.joint_criterion]
  simp only [rowCount,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,
    true_and,Test]

theorem count_iff (basis : List Tree) (q : ℕ) :
    0 < tailCount basis q ↔ ∃ f, f.Sublist basis ∧ q ≤ f.length ∧ Wicked f := by
  have hit (f : List Tree) : certified f ↔ Wicked f := by
    simp only [certified,Wicked,Proofs.row_count]
  simp only [tailCount,List.length_pos_iff_exists_mem,List.mem_filter,List.mem_sublists,
    decide_eq_true_eq,hit]

theorem Proofs.tail_count (basis : List Tree) (q : ℕ) :
    0 < tailCount basis (q+1) ↔ q < maximum basis := by
  rw [count_iff]
  obtain ⟨bound,attain⟩ := maximum_spec basis
  constructor
  · rintro ⟨f,hf,low,wicked⟩
    exact low.trans (bound f hf wicked)
  · intro h
    rcases attain with eq | ⟨f,hf,wicked,eq⟩
    · omega
    · exact ⟨f,hf,by omega,wicked⟩

theorem total_eq (basis : List Tree) : total basis = maximum basis := by
  have partialSum (k : ℕ) :
      ((List.range k).map fun q => min 1 (tailCount basis (q+1))).sum =
      min k (maximum basis) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
      have := Proofs.tail_count basis k
      omega
  unfold total
  rw [partialSum,min_eq_right]
  rcases (maximum_spec basis).2 with h | ⟨f,hf,_,eq⟩
  · omega
  · exact eq ▸ hf.length_le

/-- A finite sum of bounded integer tests for the unrestricted extremum. -/
theorem Proofs.explicit_sum (n : ℕ) :
    total (universeOn n) = maximum (universeOn n) := total_eq _

end WickedForests
