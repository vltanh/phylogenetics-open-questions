import TwoCard.Generator
import TwoCard.ConfigurationCount
import TwoCard.Probability
import TwoCard.OrbitTransfer

/-! Finite endpoints for Partial progress on the two-card almost-all question.
This file deliberately contains no theorem asserting asymptotic reconstruction
of uniform network isomorphism classes. See the explicit scope in the paper.
-/
namespace TwoCard

/-- Existence of the literal raw card is constructed from edge incidences. -/
theorem decoration_raw_card_exists {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} (hc : Simple C) (g : DecorationGeometry C S a b p)
    (x : ℕ) (hx : x ∈ S) :
    Nonempty (LeafDeletion (decorate C S a b p) x
      (decorate C (S.erase x) a b p)) :=
  ⟨decorationDeletion hc g x hx⟩

end TwoCard
