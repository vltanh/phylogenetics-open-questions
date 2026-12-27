import AlternativePenalties.Defs

open scoped BigOperators

namespace AlternativePenalties

private theorem power_mulVec {m K : ℕ} (r w : Vec K) (j : Fin m) :
    (Matrix.mulVec (fun i k => r k ^ i.val) w : Vec m) j = ∑ k, r k ^ j.val * w k := rfl

/-- Having the mass and enough moments identifies all weights at distinct rate nodes. -/
theorem enough_moments {K q : ℕ} (r p w : Vec K)
    (hr : Function.Injective r) (hq : K ≤ q + 1)
    (hp : simplex p) (hw : simplex w)
    (hm : rateMoments (q := q) r p = rateMoments r w) : p = w := by
  let V := (Matrix.vandermonde r).transpose
  have hdet : V.det ≠ 0 := by
    change (Matrix.vandermonde r).transpose.det ≠ 0
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hr
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  funext j
  change (∑ k, r k ^ j.val * p k) = ∑ k, r k ^ j.val * w k
  by_cases zero : j.val = 0
  · simp [zero, hp.2, hw.2]
  · let i : Fin q := ⟨j.val - 1, by have := j.isLt; omega⟩
    have eq := congrArg (fun m => m i) hm
    have h : i.val + 1 = j.val := by dsimp [i]; omega
    simpa only [rateMoments, h] using eq

/-- Fewer moment rows leave a nonzero perturbation at every interior weight vector. -/
theorem too_few_moments {K q : ℕ} (r π : Vec K)
    (hπ : posSimplex π) (hq : q + 1 < K) :
    ∃ w : Vec K, posSimplex w ∧ w ≠ π ∧
      rateMoments (q := q) r w = rateMoments r π := by
  classical
  let M : Matrix (Fin (q + 1)) (Fin K) ℝ := fun j k => r k ^ j.val
  have not_inj : ¬ Function.Injective M.mulVecLin := by
    intro inj
    have ranks := LinearMap.finrank_le_finrank_of_injective (f := M.mulVecLin) inj
    have impossible : K ≤ q + 1 := by simpa using ranks
    omega
  obtain ⟨u, v, eq, distinct⟩ := Function.not_injective_iff.mp not_inj
  let z : Vec K := u - v
  have zn : z ≠ 0 := sub_ne_zero.mpr distinct
  have null : M.mulVecLin z = 0 := by
    dsimp only [z]
    rw [map_sub, eq, sub_self]
  have powers (j : Fin (q + 1)) : ∑ k, r k ^ j.val * z k = 0 := congrFun null j
  have mass : ∑ k, z k = 0 := by simpa using powers ⟨0, Nat.zero_lt_succ q⟩
  have moment (j : Fin q) : ∑ k, r k ^ (j.val + 1) * z k = 0 :=
    powers ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  let bound : Fin K → ℝ := fun k => π k / (1 + |z k|)
  have pos (k : Fin K) : 0 < bound k := div_pos (hπ.1 k) (by positivity)
  have inhabited : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ bound inhabited
  let step := bound i / 2
  have step_pos : 0 < step := div_pos (pos i) zero_lt_two
  let w : Vec K := fun k => π k + step * z k
  have wpos (k : Fin K) : 0 < w k := by
    have cap := hi k (Finset.mem_univ k)
    have half : step ≤ bound k / 2 := div_le_div_of_nonneg_right cap (by norm_num)
    have halfBound : step * (1 + |z k|) ≤ π k / 2 := by
      have h : step ≤ (π k / 2) / (1 + |z k|) := by
        unfold bound at half
        rw [show π k / (1 + |z k|) / 2 = (π k / 2) / (1 + |z k|) by ring] at half
        exact half
      exact (le_div_iff₀ (by positivity)).mp h
    have lower := mul_le_mul_of_nonneg_left (neg_abs_le (z k)) step_pos.le
    dsimp [w]
    nlinarith [(hπ.1 k)]
  have wmass : ∑ k, w k = 1 := by
    simp [w, Finset.sum_add_distrib, ← Finset.mul_sum, mass, hπ.2]
  have not_same : w ≠ π := by
    intro h
    apply zn
    funext k
    have eq := congrFun h k
    change π k + step * z k = π k at eq
    have zero : step * z k = 0 := by linarith
    exact (mul_eq_zero.mp zero).resolve_left step_pos.ne'
  refine ⟨w, ⟨wpos, wmass⟩, not_same, ?_⟩
  funext j
  unfold rateMoments
  simp_rw [w, mul_add, Finset.sum_add_distrib]
  rw [show (∑ k, r k ^ (j.val + 1) * (step * z k)) = step * ∑ k, r k ^ (j.val + 1) * z k by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring, moment, mul_zero, add_zero]

end AlternativePenalties
