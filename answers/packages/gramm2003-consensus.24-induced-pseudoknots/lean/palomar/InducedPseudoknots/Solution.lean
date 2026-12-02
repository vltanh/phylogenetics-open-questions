import InducedPseudoknots.Core

namespace InducedPseudoknots

theorem cut_partition (t : Input) (parent childA childB : Fragment)
    (disjoint : Disjoint (positions childA) (positions childB))
    (covers : positions parent = positions childA ∪ positions childB) :
    cut t parent = (cut t childA \ cut t childB) ∪ (cut t childB \ cut t childA) := by
  sorry

theorem cut_map (s t : Input) (nonempty : 0 < length s) (k₁ k₂ : Nat)
    (witness : Finset Match) (aligns : induced s t witness)
    (feasible : budget s t k₁ k₂ witness) :
    ∃ f : Nat → Nat, Monotone f ∧ f 0 = 0 ∧ f (length s) = length t ∧
      (∀ i ≤ length s, i - k₁ ≤ f i ∧ f i ≤ i + k₂) ∧
      ∀ p ∈ witness, f p.1 ≤ p.2 ∧ p.2 < f (p.1 + 1) := by
  sorry

theorem derivation_sound (s t : Input) (k₁ k₂ : Nat) (band : Bool) (tree : Parse)
    (sourceValid : isMatching s) (targetValid : isMatching t) (parseValid : valid s tree)
    (image : Fragment) (mask : Finset Arc) (matches : Finset Match)
    (derivation : Derivation s t k₁ k₂ band tree image mask matches) :
    induced s t matches ∧ extendsPlacement (fragmentOf tree) image matches ∧
      correctMask t image mask matches := by
  sorry

theorem derivation_complete (s t : Input) (nonempty : 0 < length s)
    (k₁ k₂ : Nat) (band : Bool) (tree : Parse)
    (sourceValid : isMatching s) (targetValid : isMatching t)
    (parseValid : rootParse s tree)
    (witness : Finset Match) (aligns : induced s t witness) (feasible : budget s t k₁ k₂ witness) :
    Derivation s t k₁ k₂ band tree [(0, length t)] ∅ witness := by
  sorry

theorem lapcs_exact (s t : Input) (nonempty : 0 < length s) (k₁ k₂ : Nat)
    (tree : Parse) (sourceValid : isMatching s) (targetValid : isMatching t)
    (parseValid : rootParse s tree) :
    accepts s t k₁ k₂ true tree ↔
      ∃ witness, induced s t witness ∧ budget s t k₁ k₂ witness := by
  sorry

theorem aps_exact (s t : Input) (nonempty : 0 < length s) (tree : Parse)
    (sourceValid : isMatching s) (targetValid : isMatching t)
    (parseValid : rootParse s tree) :
    accepts s t (length s) 0 false tree ↔
      ∃ witness, induced s t witness ∧ witness.card = length t := by
  sorry

theorem mask_combinations (a b k : Nat) (cap : a + b ≤ k) :
    2 ^ a * 3 ^ b ≤ 3 ^ k := by
  sorry

end InducedPseudoknots
