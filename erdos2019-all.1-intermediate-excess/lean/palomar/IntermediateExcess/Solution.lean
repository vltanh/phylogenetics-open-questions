import IntermediateExcess.Main

namespace IntermediateExcessChallenge
open IntermediateExcess LinearCFI

theorem pow_ge_two_mul (r : ℕ) (hr : 4 ≤ r) : 2*r ≤ 2^(r-1) := by
  exact IntermediateExcess.pow_ge_two_mul r hr

theorem strict_excess_window (r : ℕ) (hr : 4 ≤ r) :
    3 < linearExcess r ∧ linearExcess r < formerThreshold r := by
  exact IntermediateExcess.strict_excess_window r hr

theorem intermediate_nonreconstructible (r : ℕ) (hr : 4 ≤ r) :
    ∃ m : ℕ,
      Fintype.card (Label m) = r ∧
      BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
      ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
      (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
      (3 < (graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m)) ∧
      ((graph (evenCharge m)).edgeFinset.card - Fintype.card (Vertex m) <
        formerThreshold r) := by
  exact IntermediateExcess.intermediate_nonreconstructible r hr

end IntermediateExcessChallenge
