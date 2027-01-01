module

public import CriticalCensus.ProductLaw
public import CriticalCensus.BlockCovariance
public import CriticalCensus.Primitive
public import CriticalCensus.Sharp
public import CriticalCensus.LocalLimit

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

/-- **Lemma 10** (`lem:local`). Cell construction and weighted normal comparison for descendant blocks. -/
theorem local_comparison {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hπ : Stationary M π) :
    ∃ (H : ℕ) (θ C : ℝ) (J : Noise d), 0 < H ∧ (∀ i j, 0 < (M^H) i j) ∧
      0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧ Cells b H M π θ C J ∧ LocalLimit b H M π θ C J := by
  obtain ⟨L, hL, he⟩ := hp
  have ht : 0 < 2*L := by omega
  have ht' : ∀ i j, 0 < (M^(2*L)) i j := by
    intro i j
    rw [two_mul, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ => mul_pos (he i k) (he k j)) Finset.univ_nonempty
  have hv := visible hd hb hM hπ ht'
  have hx : momentsMatch (forest b M) b (2*L) π (fun h => ((dual b M)^h).transpose)
      (gramian (dual b M) (innovation M π)) := by
    intro h hh _
    exact ⟨gramian_posDef (covariance_symm M π) hv hh,
      fun j xs hlen => block_mean hb hM hπ j h xs hlen, block_covariance hb hM hπ h⟩
  obtain ⟨θ,C,J,ht₀,ht₁,hC,hD,hE⟩ := independent_limit d _ b _ π _ _ hd hb ht hπ.1 hπ.2.1
    (product_law hM _) (support_law hb hM he) hx
  exact ⟨2*L,θ,C,J,ht,ht',ht₀,ht₁,hC,hD,hE⟩

/-- **Theorem A** (`ext:profile`). Uniform forgetting, upper rate and a fixed pair with the matching critical lower rate. -/
theorem irreducible_census {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    Forgets b M Set.univ ∧
    (∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1)) ∧
    (AtBoundary b M → ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j) := by
  obtain ⟨π,hπ⟩ := stationary_exists (by omega) hM hi
  have hp := positive_power hd hb hM hi hπ hs
  obtain ⟨H,θ,C,J,hH,hpow,ht,ht',hc,hD,hL⟩ := local_comparison hd hb hM hp hπ
  obtain ⟨D,hD₀,hupper⟩ := census_rate hd hb hH hM hs hpow ht ht' hc hD hL hπ
  exact ⟨census_forgets hd hb hH hM hs hpow ht ht' hc hD hL hπ,
    ⟨D,H,hD₀,hupper⟩,critical_distance hd hb hH hM hs hpow ht ht' hc hD hL hπ⟩

/-- **Equation 9** (`eq:profile`). Normal comparison of pairwise census distances for a stationary vector. -/
theorem irreducible_profile {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hs : Below b M) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  have hp := positive_power hd hb hM hi hπ hs
  obtain ⟨H,θ,C,J,hH,hpow,ht,ht',hc,hD,hL⟩ := local_comparison hd hb hM hp hπ
  obtain ⟨D,hD₀,hprofile⟩ := census_profile hd hb hH hM hs hpow ht ht' hc hD hL hπ
  exact ⟨D,H,hD₀,hprofile⟩

end CriticalCensus
