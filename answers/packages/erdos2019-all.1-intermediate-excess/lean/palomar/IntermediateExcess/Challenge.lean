import LinearCFI.Main

/-! Independent Challenge imports the established upstream construction;
only the three target holes below are intentional. -/
namespace IntermediateExcess

def formerThreshold (r : ℕ) : ℕ := 2^(r-1)*(r-1)-2*r
def linearExcess (r : ℕ) : ℕ := 4*r-10

end IntermediateExcess

namespace IntermediateExcessChallenge
open IntermediateExcess LinearCFI

theorem pow_ge_two_mul (r : ℕ) (hr : 4 ≤ r) : 2*r ≤ 2^(r-1) := by
  sorry

theorem strict_excess_window (r : ℕ) (hr : 4 ≤ r) :
    3 < linearExcess r ∧ linearExcess r < formerThreshold r := by
  sorry

theorem intermediate_nonreconstructible (r : ℕ) (hr : 4 ≤ r) :
    ∃ m : ℕ,
      Fintype.card (Label m) = r ∧
      BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
      ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
      (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
      (3 < (graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m)) ∧
      ((graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m) <
        formerThreshold r) := by
  sorry

end IntermediateExcessChallenge
