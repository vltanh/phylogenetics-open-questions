module

public import TripletUniqueness.Codes
public import TripletUniqueness.Examples

@[expose] public section
namespace TripletUniqueness
open scoped BigOperators

/-- After supplying the branching excess certificate from the exit hierarchy,
canonical encodings count the reduced witnesses up to labelled isomorphism. -/
theorem reduced_count_of_exit_budget (X : Taxa) (k : Nat) (P Q : Profile)
    (h : ∀ N, Reduced N → Witness k X P Q N →
      ∃ (B : Taxa) (exits rank : Nat → Nat),
        (∀ x ∈ B, 3 ≤ exits x) ∧ (∀ x ∈ B, rank x ≤ k) ∧
        (∑ x ∈ B, (exits x - 1)) ≤ X.card - 1 ∧
        (reticulations N).card ≤ ∑ x ∈ B, rank x) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard := by
  have hb (N : Network) (hN : Reduced N ∧ Witness k X P Q N) :
      N.legal X ∧ N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
    obtain ⟨B,exits,rank,he,hr,hex,hc⟩ := h N hN.1 hN.2
    exact ⟨hN.2.1, reduced_size_of_exit_budget X k N hN.2.1 B exits rank he hr hex hc⟩
  simpa only [reducedCodes, and_assoc] using bounded_code_representatives X _ _ hb

end TripletUniqueness
