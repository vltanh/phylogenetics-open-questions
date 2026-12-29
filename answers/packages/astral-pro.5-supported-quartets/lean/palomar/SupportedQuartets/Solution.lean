import SupportedQuartets.Tripartitions

namespace SupportedQuartetsChallenge

open SupportedQuartets

variable {Copy Species Node Edge : Type} [DecidableEq Species] [DecidableEq Node]

theorem supported_classes_have_one_topology
    (B : Scaffold Copy Species Node) (edges : Finset Edge) (side : Edge → Copy → Bool)
    (originalClasses : ∀ q r : Quartet Copy, Eligible B q → Eligible B r →
      key B q = key B r → speciesSplit B q = speciesSplit B r)
    (q r : Quartet Copy) (hq : Retained B edges side q) (hr : Retained B edges side r)
    (sameKey : key B q = key B r) : speciesSplit B q = speciesSplit B r := by
  sorry

theorem supported_equals_native_on_binary_support
    (B : Scaffold Copy Species Node) (edges : Finset Edge) (side : Edge → Copy → Bool)
    (qs : Finset (Quartet Copy)) (S : SpeciesTree Species)
    (binarySupport : ∀ q ∈ qs, Eligible B q → HasWitness edges side q (B.topology q)) :
    supportedKeys B edges side qs S = nativeKeys B qs S := by
  sorry

theorem no_vote_for_an_original_star
    (B : Scaffold Copy Species Node) (edges : Finset Edge) (side : Edge → Copy → Bool)
    (q : Quartet Copy) (star : ∀ i : Fin 3, ¬ HasWitness edges side q i) :
    ¬ Retained B edges side q := by
  sorry

theorem score_monotone_under_contraction
    (B : Scaffold Copy Species Node) (after before : Finset Edge) (side : Edge → Copy → Bool)
    (retainedEdges : after ⊆ before) (qs : Finset (Quartet Copy)) (S : SpeciesTree Species) :
    (supportedKeys B after side qs S).card ≤ (supportedKeys B before side qs S).card := by
  sorry

theorem witness_iff_unique_pairing_minimum
    (edges : Finset Edge) (side : Edge → Copy → Bool) (q : Quartet Copy)
    (compatible : ∀ i j : Fin 3, HasWitness edges side q i → HasWitness edges side q j → i = j)
    (i : Fin 3) :
    HasWitness edges side q i ↔
      ∀ j : Fin 3, j ≠ i → pairingSum edges side q i < pairingSum edges side q j := by
  sorry


section ImplicitWeights

variable {S : Type} [DecidableEq S]

/-- Pair support is equivalent to an intersection of first-marked-subtree signatures. -/
theorem signatures_iff_pair_support (X : ChildSide S) (a b : S) :
    SharesPiece X {a,b} ↔ (signature X a ∩ signature X b).Nonempty := by
  sorry

/-- The balanced term counts the union of the two independent witness choices. -/
theorem balanced_supported_count (L R : ChildSide S) (P : Fin 3 → Finset S)
    (i j k : Fin 3) (j_ne_k : j ≠ k)
    (disjointParts : ∀ a b, a ≠ b → Disjoint (P a) (P b)) :
    balancedAt L R P i j k =
      let left := (supportedColorPairs L P i i).card
      left*(colorSpecies R P j).card*(colorSpecies R P k).card +
        (Nat.choose (colorSpecies L P i).card 2-left)*(supportedColorPairs R P j k).card := by
  sorry

/-- Counting explicit local classes gives the implicit tripartition weight. -/
theorem implicit_anchor_counts_classes (L R : ChildSide S) (outside : Finset S)
    (P : Fin 3 → Finset S)
    (disjointParts : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (disjointSides : Disjoint L.species R.species ∧
      Disjoint L.species outside ∧ Disjoint R.species outside) :
    implicitAnchorWeight L R outside P = explicitAnchorWeight L R outside P := by
  sorry

end ImplicitWeights

end SupportedQuartetsChallenge
