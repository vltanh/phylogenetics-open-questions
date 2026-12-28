module

public import TripletPareto.Main

@[expose] public section
namespace TripletParetoChallenge
open TripletPareto

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  exact TripletPareto.fitScore_le_rawScore t

theorem split_certificate : ∀ A B : Mask, disjoint A B = true →
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  exact TripletPareto.split_certificate

theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  exact TripletPareto.rawScore_le_upper t ht

theorem fitScore_le_36 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 36 := by
  exact TripletPareto.fitScore_le_36 t ht hfull

theorem witness_score : fitScore witness = 36 := by
  exact TripletPareto.witness_score

theorem input_scores : ∀ t ∈ profile, fitScore t = 36 := by
  exact TripletPareto.input_scores

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20] := by
  exact TripletPareto.input_triple_counts

theorem pareto_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    Valid witness ∧ leaves witness = 63 ∧
    (∀ t, Valid t → leaves t = 63 → fitScore t ≤ fitScore witness) ∧
    (∀ t ∈ profile, Displays t (0, 1, 2)) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  exact TripletPareto.pareto_counterexample

end TripletParetoChallenge
