module

public import CriticalCensus.ProductLaw
public import CriticalCensus.BlockCovariance
public import CriticalCensus.Primitive
public import CriticalCensus.Sharp

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem local_comparison {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hπ : Stationary M π) (hCLT : FixedLatticeLimit d) :
    ∃ (H : ℕ) (θ C : ℝ) (J : Noise d), 0 < H ∧ (∀ i j, 0 < (M^H) i j) ∧
      0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧ Cells b H M π θ C J ∧ LocalLimit b H M π θ C J := by
  sorry

theorem irreducible_census {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) (hCLT : FixedLatticeLimit d) :
    Forgets b M Set.univ ∧
    (∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1)) ∧
    (AtBoundary b M → ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j) := by
  sorry

theorem irreducible_profile {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hs : Below b M) (hCLT : FixedLatticeLimit d) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  sorry

end CriticalCensus
