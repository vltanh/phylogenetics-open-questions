module

public import CriticalCensus.Frequency
public import CriticalCensus.IntegralError
public import CriticalCensus.InverseNormal
public import CriticalCensus.Basis

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem pointwise_estimate {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {L : Frame d} {S : Set (Fin d → ℤ)}
    (hd : 0 < d) (hb : 2 ≤ b) (hp : independent F b H) (hm : momentsMatch F b H π A V)
    (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hg : gridded F H L) (hl : latticeFrame S L) (hz : 0 ∈ S)
    (hs : ∀ i, ∀ v ∈ S, ∃ y, occurs F h i y ∧ v = projected y) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ j, ∀ xs : Level (d+1), xs.length = b^j →
    let μ := (A h).mulVec (centered b π j xs)
    let p := blend F (spread L b π) j h xs
    ∀ z, |p z - K * density (V h) (z-μ)| ≤
      D * (1/scale b j + imbalance π (scale b j) xs) := by
  sorry

end CriticalCensus
