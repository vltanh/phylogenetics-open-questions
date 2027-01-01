module

public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

private theorem gramian_posDef {d H n : ℕ} {B W : Channel d}
    (hs : W.transpose = W) (ho : observed B W H) (hn : H ≤ n) :
    (gramian B W n).PosDef := by
  obtain ⟨hW, K, hK, hobs⟩ := ho
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · simp only [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, gramian, Matrix.transpose_sum,
      Matrix.transpose_mul, hs, Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro v hv
    rw [star_trivial]
    change 0 < form (gramian B W n) v
    rw [← energy_identity]
    have hstrict : 0 < energy B W H v :=
      pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le (hobs v)) hK.le
    exact hstrict.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) fun _ _ _ => hW _)

private theorem dual_cauchy_posDef {d : ℕ} {G : Channel d} (hG : G.PosDef) (w m : Vec d) :
    0 ≤ form G⁻¹ m ∧ (dotProduct w m)^2 ≤ form G w * form G⁻¹ m := by
  let x := G⁻¹.mulVec m
  have hx : G.mulVec x = m := by
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.one_mulVec]
  have hcross : dotProduct x (G.mulVec w) = dotProduct w m := by
    rw [hG.isHermitian.isSymm.dotProduct_mulVec_comm, hx]
  have hquad (t : ℝ) :
      0 ≤ form G w * (t * t) + (-2 * dotProduct w m) * t + form G⁻¹ m := by
    refine (hG.posSemidef.dotProduct_mulVec_nonneg (x - t • w)).trans_eq ?_
    change _ = _ + dotProduct m x
    simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, dotProduct_comm x m,
      form]
    ring
  constructor
  · simpa using hquad 0
  · have h := discrim_le_zero hquad
    unfold discrim at h
    linarith only [h]

theorem dual_cauchy {d H : ℕ} (B W : Channel d)
    (hs : W.transpose = W) (ho : observed B W H)
    {n : ℕ} (hn : H ≤ n) (w m : Vec d) :
    0 ≤ form (gramian B W n)⁻¹ m ∧
    (dotProduct w m)^2 ≤ energy B W n w * form (gramian B W n)⁻¹ m := by
  rw [energy_identity]
  exact dual_cauchy_posDef (gramian_posDef hs ho hn) w m

end CriticalCensus
