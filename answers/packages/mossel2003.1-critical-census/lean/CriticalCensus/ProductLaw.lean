module

public import CriticalCensus.Lattice

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem product_law {d b : ℕ} {M : Channel (d+1)} (hM : Stochastic M) (H : ℕ) :
    independent (forest b M) b H := by
  intro n _
  refine ⟨fun f => by simp, forest_append hM b n, fun i =>
    ⟨forest_const hM b n [i], forest_lin b M n [i], ?_⟩⟩
  exact fun _ _ h => forest_mono hM b n [i] fun t ht => h t (by simpa using ht)

theorem support_law {d b L : ℕ} {M : Channel (d+1)} (hb : 2 ≤ b) (hM : Stochastic M)
    (hpow : ∀ i j, 0 < (M^L) i j) : commonSpan (forest b M) (2*L) := by
  obtain ⟨hz,ha,hs⟩ := common_lattice hb hM hpow
  refine ⟨blockSet b M L, b^L, pow_pos (by omega) _, hz, ?_, hs⟩
  simpa using ha

end CriticalCensus
