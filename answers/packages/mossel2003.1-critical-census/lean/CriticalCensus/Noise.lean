module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

private theorem row_variance {q : ℕ} {M : Channel q} (hM : Stochastic M)
    (w : Vec q) (i : Fin q) :
    (∑ j, M i j * (w j - M.mulVec w i)^2) =
      (∑ j, M i j * (w j)^2) - (M.mulVec w i)^2 := by
  let m := M.mulVec w i
  calc
    _ = ∑ j, (M i j * (w j)^2 - M i j * w j * (2*m) + M i j * m^2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [m]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hM.2 i, show (∑ j, M i j * w j) = m from rfl]
      dsimp [m]
      ring

private theorem innovation_mulVec {d : ℕ} (M : Channel (d+1)) (π : Vec (d+1))
    (v : Vec d) (j : Fin d) :
    (innovation M π).mulVec v j =
      ∑ i, π i * (M i j.castSucc * v j - M i j.castSucc * M.mulVec (lifted v) i) := by
  have hm (i : Fin (d+1)) : M.mulVec (lifted v) i = ∑ k : Fin d, M i k.castSucc * v k := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, lifted]
  change (∑ k, innovation M π j k * v k) = _
  simp only [innovation, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, mul_assoc, hm i, Finset.mul_sum]

theorem noise_variance {d : ℕ} {M : Channel (d+1)} (π : Vec (d+1))
    (hM : Stochastic M) (v : Vec d) :
    form (innovation M π) v =
      ∑ i, π i * ∑ j, M i j * (lifted v j - M.mulVec (lifted v) i)^2 := by
  unfold form dotProduct
  simp only [innovation_mulVec, Finset.mul_sum, mul_left_comm (v _) (π _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, row_variance hM]
  congr 1
  have e (j : Fin d) :
      v j * (M i j.castSucc * v j - M i j.castSucc * M.mulVec (lifted v) i) =
        M i j.castSucc * (v j)^2 - M i j.castSucc * v j * M.mulVec (lifted v) i := by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, lifted, pow_two]

end CriticalCensus
