module

public import CriticalCensus.WeightedError
public import CriticalCensus.Absorb
public import CriticalCensus.Pointwise
public import CriticalCensus.BlendMoment

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem height_limit {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {L : Frame d} {S : Set (Fin d → ℤ)}
    (hd : 0 < d) (hb : 2 ≤ b) (hp : independent F b H) (hm : momentsMatch F b H π A V)
    (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hg : gridded F H L) (hl : latticeFrame S L) (hz : 0 ∈ S)
    (hs : ∀ i, ∀ v ∈ S, ∃ y, occurs F h i y ∧ v = projected y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (xs : Level (d+1)), xs.length = b^j →
    let μ := (A h).mulVec (centered b π j xs)
    let w := weighted (blend F (spread L b π) j h xs) (fun z => density (V h) (z-μ)) μ
    Integrable w ∧ (∫ z, w z) ≤ C * residual b π (1/b) j xs := by
  sorry

end CriticalCensus
