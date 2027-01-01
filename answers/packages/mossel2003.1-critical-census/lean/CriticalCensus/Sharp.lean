module

public import CriticalCensus.Normal
public import CriticalCensus.Duality
public import CriticalCensus.Rotation
public import CriticalCensus.Profile

@[expose] public noncomputable section

namespace CriticalCensus

theorem critical_distance {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hp : Primitive M) (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C)
    (hR : RoundedProfile b H (dual b M) (innovation M π) π C decode)
    (he : Critical (dual b M)) :
    ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j := by
  sorry

end CriticalCensus
