module

public import CriticalCensus.Drift
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem root_score {d : ℕ} (b : ℕ) (π : Vec (d+1)) (w : Vec d) (j : Fin (d+1)) :
    dotProduct w (centered b π 0 [j]) = lifted w j - dotProduct (lifted w) π := by
  calc
    _ = ∑ i, lifted w i * ((counts [j] i : ℝ) - π i) := by
      rw [Fin.sum_univ_castSucc]
      simp [dotProduct, centered, lifted]
    _ = _ := by
      simp [counts, List.count_singleton, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite]

theorem variance_signal {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    let m := fun j => forest b M h [j] (fun ys => dotProduct u (centered b π h ys))
    (∑ i, π i * ∑ j, M i j * (m j - M.mulVec m i)^2) =
      form (innovation M π) (((dual b M)^h).mulVec u) := by
  intro m
  let w := ((dual b M)^h).mulVec u
  let c := dotProduct (lifted w) π
  have hm (j : Fin (d+1)) : m j = lifted w j - c := by
    have hmean := block_mean hb hM hπ 0 h [j] (by simp) u
    rw [Nat.zero_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hmean
    exact hmean.trans (root_score b π w j)
  have hMm (i : Fin (d+1)) : M.mulVec m i = M.mulVec (lifted w) i - c := by
    simp only [Matrix.mulVec, dotProduct, hm, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hM.2 i, one_mul]
  rw [noise_variance π hM]
  simp only [hm, hMm, sub_sub_sub_cancel_right, w]

end CriticalCensus
