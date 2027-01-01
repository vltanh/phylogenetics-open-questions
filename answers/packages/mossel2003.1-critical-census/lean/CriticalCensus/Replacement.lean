module

public import CriticalCensus.Forest
public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

theorem census_gaussian {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hC : Centering b M π θ C) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i f, box f →
      |law b M n i f - transition (dual b M) (innovation M π) n (f ∘ decode n)
        (centered b π 0 [i])| ≤ D / ((n:ℝ)+1) := by
  sorry

end CriticalCensus
