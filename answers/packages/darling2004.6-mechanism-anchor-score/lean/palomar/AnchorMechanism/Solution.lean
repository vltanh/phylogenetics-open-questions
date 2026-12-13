import AnchorMechanism.Challenge

namespace AnchorMechanismChallenge

open AnchorMechanism
open scoped BigOperators

theorem best_end_recurrence {A : ℕ} (T : Template) (anchors : Fin A → Anchor)
    (valid : ∀ i, (anchors i).Valid) (s : Fin A → ℚ) (i : Fin A)
    (fit : eligible T (anchors i)) :
    optimum s (endChains T anchors i) = (s i : WithBot ℚ) +
      max 0 ((predecessors T anchors i).sup (fun j => optimum s (endChains T anchors j))) := by
  sorry

theorem mass_end_recurrence {A : ℕ} (T : Template) (anchors : Fin A → Anchor)
    (valid : ∀ i, (anchors i).Valid) (f : Fin A → ℚ) (i : Fin A)
    (fit : eligible T (anchors i)) :
    mass f (endChains T anchors i) = f i *
      (1 + ∑ j ∈ predecessors T anchors i, mass f (endChains T anchors j)) := by
  sorry

theorem cell_chain_invariance {A : ℕ} (T U : Template) (anchors : Fin A → Anchor)
    (hT : T.Valid) (hU : U.Valid) (valid : ∀ i, (anchors i).Valid)
    (same : SameCells T U anchors) :
    chains T anchors = chains U anchors := by
  sorry

theorem cut_cell_multiplicity {k : ℕ} (cells : Fin k → Finset ℤ)
    (count : Fin k → ℕ)
    (disjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j)) :
    {C : Finset ℤ | (∀ x ∈ C, ∃ i, x ∈ cells i) ∧
      ∀ i, (C ∩ cells i).card = count i}.ncard =
      ∏ i, Nat.choose (cells i).card (count i) := by
  sorry

theorem score_equivalence {A : ℕ} (T U : Template) (anchors : Fin A → Anchor)
    (valid : ∀ i, (anchors i).Valid) :
    ((∀ s, optimum s (chains T anchors) = optimum s (chains U anchors)) ↔
      SameSinglesPairs T U anchors) ∧
    ((∀ f : Fin A → ℚ, (∀ i, 0 ≤ f i) →
      mass f (chains T anchors) = mass f (chains U anchors)) ↔
      SameSinglesPairs T U anchors) := by
  sorry

theorem inversion_cut_domain {A : ℕ} (N s L R P Q a b : ℤ)
    (anchors : Fin A → Anchor) (valid : RigidInput N anchors)
    (support : InversionData anchors s L R P Q N) :
    RigidFit ⟨N,.inversion,[a,b]⟩ anchors ↔
      b = s-a ∧ max P (s-Q) ≤ a ∧ a ≤ min L (s-R) := by
  sorry

theorem direct_swap_domain {A : ℕ} (N alpha beta a b c : ℤ)
    (anchors : Fin A → Anchor) (valid : RigidInput N anchors)
    (support : SwapData anchors alpha beta) :
    RigidFit ⟨N,.leftMovesRight,[a,b,c]⟩ anchors ↔
      0 ≤ a ∧ c ≤ N ∧ b = a+alpha ∧ c = b+beta ∧
      ∀ i, let x := anchors i
        (x.y₀-x.x₀ = beta → a ≤ x.x₀ ∧ x.x₁ ≤ b) ∧
        (x.y₀-x.x₀ = -alpha → b ≤ x.x₀ ∧ x.x₁ ≤ c) ∧
        (x.y₀ = x.x₀ → x.x₁ ≤ a ∨ c ≤ x.x₀) := by
  sorry

theorem swapped_blocks_same_map (N a b c : ℤ) (x : Anchor) :
    image ⟨N,.leftMovesRight,[a,b,c]⟩ x =
    image ⟨N,.rightMovesLeft,[a,b,c]⟩ x := by
  sorry

end AnchorMechanismChallenge
