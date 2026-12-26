module
public import MarkedSplits.Results
public noncomputable section

namespace MarkedSplitsChallenge
open MarkedSplits

theorem mark_invisible {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = (hidden H).card ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  exact MarkedSplits.mark_invisible hp hc

theorem hidden_cap {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    (hidden H).card ≤ 2 * rank H.G := by
  exact MarkedSplits.hidden_cap hp hc

theorem augmented_forest_list :
    ∃ c : ℕ, ∀ (P Q : Profile) (F : Forest) (k j : ℕ), good P → good Q →
    P.taxa ⊆ Q.taxa → (Q.taxa \ P.taxa).card = j → F.card ≤ k+1 →
    ∃ L : Finset Forest, L.card ≤ 2^(c*(k+j+1)) ∧
      ∀ J, compact Q J → agrees P Q J → rank J.G ≤ k →
        restrictForest (deletionForest J Q.taxa) P.taxa = F → deletionForest J Q.taxa ∈ L := by
  exact MarkedSplits.augmented_forest_list

theorem small_split_search : BoundedSearch false (fun q => q.k + q.s*(Nat.log2 (q.k+2)+1)) := by
  exact MarkedSplits.small_split_search

theorem outside_hull {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (hp : good P) (hc : compact P H) (hv : v ∈ hidden H)
    (hi : (post (H.paths i) v).Nonempty) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  exact MarkedSplits.outside_hull i hp hc hv hi hC

theorem bounded_width_search : BoundedSearch true (fun q => q.k + q.s*(Nat.log2 (q.w+1)+1)) := by
  exact MarkedSplits.bounded_width_search

end MarkedSplitsChallenge
