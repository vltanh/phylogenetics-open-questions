import SupportedQuartets.Defs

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

end SupportedQuartetsChallenge
