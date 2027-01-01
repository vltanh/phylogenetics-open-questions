module

public import CriticalCensus.Stride

@[expose] public noncomputable section

namespace CriticalCensus

theorem expansion_excludes_disk {q : ℕ} {T : Channel q}
    (ht : ∀ i j, 0 ≤ T i j) {u : Vec q} (hu : ∀ i, 0 ≤ u i)
    (hn : ∃ i, 0 < u i) {t : ℝ} (hp : 1 < t)
    (he : ∀ i, t * u i ≤ T.mulVec u i) :
    ¬ spectralBound T := by
  sorry

end CriticalCensus
