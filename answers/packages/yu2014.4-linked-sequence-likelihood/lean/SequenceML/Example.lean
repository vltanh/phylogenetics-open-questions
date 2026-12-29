module

public import SequenceML.Fixture
public import SequenceML.Root

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

def linked (s : ℕ) : ℚ :=
  ∑ r : Alignment 2 s, linearWeight (constantData s) r * rootFactor halfRate r 2 tips

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma fixture_one : linked 1 = 5/32 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma fixture_two : linked 2 = 7/256 := by decide +kernel

lemma fixture_value (s : ℕ) :
    ancestral halfRate (constantData s) 2 tips [] = (linked s:ℝ) := by
  rw [Proof.root_transfer,linked,Rat.cast_sum]
  exact Finset.sum_congr rfl fun r _ => by simp [moment]

/-- `ex:linkage` Using independent genealogies for the sites changes the likelihood of a constant alignment. -/
theorem Proof.linkage :
    ancestral halfRate (constantData 1) 2 tips [] = 5/32 ∧
    ancestral halfRate (constantData 2) 2 tips [] = 7/256 ∧
    ancestral halfRate (constantData 2) 2 tips [] -
      (ancestral halfRate (constantData 1) 2 tips [])^2 = 3/1024 := by
  norm_num [fixture_value,fixture_one,fixture_two]

end
end SequenceML
