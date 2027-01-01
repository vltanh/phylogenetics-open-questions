module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem lattice_frame {d k : ℕ} {S : Set (Fin d → ℤ)} (hk : 0 < k)
    (ha : ∀ a : Fin d, (fun i => if i = a then (k:ℤ) else 0) ∈ S) :
    ∃ L : Frame d, latticeFrame S L := by
  sorry

end CriticalCensus
