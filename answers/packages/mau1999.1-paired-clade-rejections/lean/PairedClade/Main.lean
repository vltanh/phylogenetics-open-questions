import PairedClade.Defs

open MeasureTheory

namespace PairedClade

/-- The weighted mass placed on the directed pair equals its reverse. -/
theorem swap_flux_symmetric {X : Type*} [MeasurableSpace X] (p : Chart X) (x : X) :
    p.weight x * addedMass p.reference p.weight p.proposal p.swap p.eligible x =
      p.weight (p.swap x) * addedMass p.reference p.weight p.proposal p.swap p.eligible (p.swap x) := by
  -- Change the probe variable by `p.swap_preserving` and use `min_comm` twice.
  -- Then rewrite the weighted Metropolis factor as the minimum of the two weights.
  sorry

/-- Symmetric proposals and the Metropolis ratio give the unmodified reversible kernel. -/
theorem original_reversible {X : Type*} [MeasurableSpace X] (p : Chart X) :
    reversible p.reference p.weight p.original := by
  -- The first-stage flux is q(x,z) times the minimum of the two weights.
  sorry

/-- The added probability fits inside the original holding probability. -/
theorem added_mass_bounds {X : Type*} [MeasurableSpace X] (p : Chart X) (x : X)
    (hx : 0 < p.weight x) :
    let mass := addedMass p.reference p.weight p.proposal p.swap p.eligible x
    0 ≤ mass ∧ mass ≤ 1 - ∫ z, p.proposal x z * firstAccept p.weight x z ∂p.reference := by
  -- Both uniforms give nonnegative factors. The first rejection is necessary.
  sorry

/-- Theorem 1 in a fixed planar coordinate chart. -/
theorem chart_reversible_and_dominant {X : Type*} [MeasurableSpace X]
    (p : Chart X) :
    reversible p.reference p.weight p.modified ∧ dominatesOffDiagonal p.original p.modified := by
  -- The new pair flow is reversible by `swap_flux_symmetric`; its diagonal
  -- subtraction is symmetric. The added mass is nonnegative on off-diagonal sets.
  sorry

/-- Theorem 1 projected to physical trees. `hOrient` supplies the conditional
    uniform representation law. `hMeasurable` is the required kernel measurability. -/
theorem projected_reversible_and_dominant {Tree X : Type*} [MeasurableSpace Tree] [MeasurableSpace X]
    (p : Chart X) (treeLaw : Measure Tree) (count : ℕ) (hCount : 0 < count)
    (decode : X → Tree) (represent : Tree → Fin count → X)
    (hDecode : Measurable decode) (hRepresent : ∀ t i, decode (represent t i) = t)
    (hOrient : ∀ f : X → ℝ, Measurable f →
      (∫ x, p.weight x * f x ∂p.reference) =
        ∫ t, mean count (fun i => f (represent t i)) ∂treeLaw)
    (hRepresentMeasurable : ∀ i, Measurable (fun t => represent t i))
    (hMeasurable : ∀ B : Set X, MeasurableSet B → Measurable (fun x => p.modified x B)) :
    reversible treeLaw (fun _ => 1) (projected decode represent p.modified) ∧
      dominatesOffDiagonal (projected decode represent p.original)
        (projected decode represent p.modified) := by
  -- Apply chart reversibility to the preimages of the sets, then average.
  -- A set excluding the current physical tree excludes every current representation.
  sorry

/-- The symmetric alignment gives equal posterior density in both charts' resolutions. -/
theorem symmetric_triplet_weight (x : Heights) : tripletWeight x = tripletWeight (swapHeights x) := by
  -- Renumber the Fin 3 column product by the cyclic permutation of leaf labels.
  sorry

/-- Proposition 2 in any orientation of the three-tip example. -/
theorem triplet_switch_bound (x : Heights) (hx : nearPriorEdge x) :
    baseline volume tripletWeight tripletProposal x (otherCherry x) = 0 ∧
    1 / 4 ≤ updated volume tripletWeight tripletProposal swapHeights
      (fun _ => true) x (otherCherry x) := by
  -- The walk's intervals are positive and disjoint. Above-age-one proposals
  -- have zero weight in both orientations and their rectangle has mass at least 1/4.
  -- Positivity of the transition probabilities gives `firstAccept ... x (swapHeights x) = 1`.
  sorry

/-- The example covers a positive-volume rectangle with positive weight. -/
theorem triplet_strict_positive_mass :
    0 < ∫ x : Heights, tripletWeight x * hit {x | nearPriorEdge x} x := by
  -- Each site probability is positive at strictly ordered, bounded positive ages.
  -- The allowed times contain an open rectangle of positive volume.
  sorry

end PairedClade
