import PairedClade.Main

open MeasureTheory PairedClade

namespace PairedCladeChallenge

theorem swap_flux_symmetric {X : Type*} [MeasurableSpace X] (p : Chart X) (x : X) :
    p.weight x * addedMass p.reference p.weight p.proposal p.swap p.eligible x =
      p.weight (p.swap x) * addedMass p.reference p.weight p.proposal p.swap p.eligible (p.swap x) := PairedClade.swap_flux_symmetric p x

theorem original_reversible {X : Type*} [MeasurableSpace X] (p : Chart X) :
    reversible p.reference p.weight p.original := PairedClade.original_reversible p

theorem added_mass_bounds {X : Type*} [MeasurableSpace X] (p : Chart X) (x : X)
    (hx : 0 < p.weight x) :
    let mass := addedMass p.reference p.weight p.proposal p.swap p.eligible x
    0 ≤ mass ∧ mass ≤ 1 - ∫ z, p.proposal x z * firstAccept p.weight x z ∂p.reference := PairedClade.added_mass_bounds p x hx

theorem chart_reversible_and_dominant {X : Type*} [MeasurableSpace X]
    (p : Chart X) :
    reversible p.reference p.weight p.modified ∧ dominatesOffDiagonal p.original p.modified := PairedClade.chart_reversible_and_dominant p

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
        (projected decode represent p.modified) := PairedClade.projected_reversible_and_dominant p treeLaw count hCount decode represent hDecode hRepresent hOrient hRepresentMeasurable hMeasurable

theorem symmetric_triplet_weight (x : Heights) : tripletWeight x = tripletWeight (swapHeights x) := PairedClade.symmetric_triplet_weight x

theorem triplet_switch_bound (x : Heights) (hx : nearPriorEdge x) :
    baseline volume tripletWeight tripletProposal x (otherCherry x) = 0 ∧
    1 / 4 ≤ updated volume tripletWeight tripletProposal swapHeights
      (fun _ => true) x (otherCherry x) := PairedClade.triplet_switch_bound x hx

theorem triplet_strict_positive_mass :
    0 < ∫ x : Heights, tripletWeight x * hit {x | nearPriorEdge x} x := PairedClade.triplet_strict_positive_mass

end PairedCladeChallenge
