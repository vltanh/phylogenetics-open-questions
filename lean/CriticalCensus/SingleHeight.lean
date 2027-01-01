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
  obtain ⟨K, E, hK, hE, hpoint⟩ :=
    pointwise_estimate hd hb hp hm hπ hπ' hh hh' hg hl hz hs
  obtain ⟨B, hB, hfourth⟩ := uniform_fourth hb hp hm hh hh' L
  obtain ⟨D, hD, hweight⟩ := weighted_error hd (hm h hh hh').1 hK hB
  obtain ⟨C, hC, habsorb⟩ := absorb_error (d := d) hb hD hE
  refine ⟨C, hC, ?_⟩
  intro j xs hx μ w
  obtain ⟨P, hP⟩ := finite_representation hp hh xs
  obtain ⟨hn, hi, hmass⟩ := blend_probability (j := j) hP hb L π
  obtain ⟨hi₄, h₄⟩ := hfourth j xs hx
  have hR : 1 ≤ ((j:ℝ) + 1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have herr := (abs_nonneg _).trans (hpoint j xs hx μ)
  obtain ⟨iw, hw⟩ := hweight μ _ hn hi hmass hi₄ h₄ _ _ hR herr (hpoint j xs hx)
  exact ⟨iw, hw.trans (habsorb j π xs)⟩

end CriticalCensus
