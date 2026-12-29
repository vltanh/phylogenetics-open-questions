import QuartetSignatures.Main

namespace QuartetSignaturesChallenge
open QuartetSignatures

theorem quartet_realization (t : Tree) (s : Sig4 t) :
    ∃ c : Choice t, selectedSize c = 4 ∧ prune c = .four s := by
  exact QuartetSignatures.quartet_realization t s

theorem quartet_classification {t : Tree} (c : Choice t) (hc : selectedSize c = 4) :
    ∃ s : Sig4 t, prune c = .four s := by
  exact QuartetSignatures.quartet_classification c hc

theorem quartet_depth_formula (t : Tree) :
    Fintype.card (Sig4 t) + depthSum t = (internalCount t).choose 2 + depthPairs t := by
  exact QuartetSignatures.quartet_depth_formula t

theorem quartet_recursion (l r : Tree) :
    Fintype.card (Sig4 (.fork l r)) = Fintype.card (Sig4 l) + Fintype.card (Sig4 r) +
      Fintype.card (Sig3 l) + Fintype.card (Sig3 r) +
      Fintype.card (Sig2 l) * Fintype.card (Sig2 r) := by
  exact QuartetSignatures.quartet_recursion l r

theorem quartet_upper_bound (t : Tree) :
    Fintype.card (Sig4 t) ≤ (internalCount t).choose 3 := by
  exact QuartetSignatures.quartet_upper_bound t

theorem caterpillar_quartets (n : ℕ) : Fintype.card (Sig4 (caterpillar n)) = n.choose 3 := by
  exact QuartetSignatures.caterpillar_quartets n

theorem four_slot_product {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → ℕ) (g : β → ℕ)
    (h : γ → ℕ) (k : δ → ℕ) :
    ((∑ a ∈ A, f a) * (∑ b ∈ B, g b)) * ((∑ c ∈ C, h c) * (∑ d ∈ D, k d)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, (f a * g b) * (h c * k d) := by
  exact QuartetSignatures.four_slot_product A B C D f g h k

end QuartetSignaturesChallenge
