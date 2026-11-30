module

public import SignedStar.Main

@[expose] public section

namespace SignedStar

@[simp] theorem tripod_mass (t : ℝ) : mass (tripodWeights t) = 1 := by
  norm_num [mass, tripodWeights, Fin.sum_univ_succ]

theorem tripod_moment (t : ℝ) (a : Fin 3) :
    moment (tripodWeights t) tripodData a =
      if a = 0 then -3 else if a = 1 then 1 + 2*t else 1 - 2*t := by
  fin_cases a <;> norm_num [moment, tripodWeights, tripodData, Fin.sum_univ_succ] <;> ring

theorem tripod_positive_minimizer (t : ℝ) (ht : 0 < t) (x : Star (Fin 3)) :
    IsMinimizer (tripodWeights t) tripodData x ↔
      x.ray = 1 ∧ x.radius = 1 + 2*t := by
  have hW : 0 < mass (tripodWeights t) := by rw [tripod_mass]; norm_num
  have hp : 0 < moment (tripodWeights t) tripodData 1 := by
    rw [tripod_moment]
    norm_num
    linarith
  have hs : ∀ b : Fin 3, b ≠ 1 →
      moment (tripodWeights t) tripodData b < moment (tripodWeights t) tripodData 1 := by
    intro b hb
    fin_cases b <;> simp_all [tripod_moment] <;> linarith
  rw [unique_ray_minimizer_iff _ _ hW 1 hp hs, tripod_moment, tripod_mass]
  norm_num

theorem tripod_negative_minimizer (t : ℝ) (ht : t < 0) (x : Star (Fin 3)) :
    IsMinimizer (tripodWeights t) tripodData x ↔
      x.ray = 2 ∧ x.radius = 1 - 2*t := by
  have hW : 0 < mass (tripodWeights t) := by rw [tripod_mass]; norm_num
  have hp : 0 < moment (tripodWeights t) tripodData 2 := by
    rw [tripod_moment]
    norm_num
    linarith
  have hs : ∀ b : Fin 3, b ≠ 2 →
      moment (tripodWeights t) tripodData b < moment (tripodWeights t) tripodData 2 := by
    intro b hb
    fin_cases b <;> simp_all [tripod_moment] <;> linarith
  rw [unique_ray_minimizer_iff _ _ hW 2 hp hs, tripod_moment, tripod_mass]
  norm_num

theorem tripod_zero_minimizer (x : Star (Fin 3)) :
    IsMinimizer (tripodWeights 0) tripodData x ↔
      (x.ray = 1 ∨ x.ray = 2) ∧ x.radius = 1 := by
  have hW : 0 < mass (tripodWeights 0) := by rw [tripod_mass]; norm_num
  have hall : ∀ a : Fin 3, positiveMoment (tripodWeights 0) tripodData a ≤ 1 := by
    intro a
    fin_cases a <;> norm_num [positiveMoment, tripod_moment]
  rw [minimizer_iff _ _ hW]
  constructor
  · rintro ⟨hr, hmax⟩
    have hne : x.ray ≠ 0 := by
      intro he
      have hc := hmax 1
      norm_num [positiveMoment, tripod_moment, he] at hc
    have hj : x.ray = 1 ∨ x.ray = 2 := by
      have hh := x.ray.isLt
      omega
    refine ⟨hj, ?_⟩
    rcases hj with hj | hj <;>
      simpa [positiveMoment, tripod_moment, tripod_mass, hj] using hr
  · rintro ⟨hj, hr⟩
    have hm : positiveMoment (tripodWeights 0) tripodData x.ray = 1 := by
      rcases hj with hj | hj <;> norm_num [positiveMoment, tripod_moment, hj]
    exact ⟨by simpa [hm, tripod_mass] using hr, by simpa only [hm] using hall⟩

theorem no_continuous_selector (f : ℝ → Star (Fin 3))
    (hf : ∀ t, IsMinimizer (tripodWeights t) tripodData (f t)) :
    ¬ ContinuousAt f 0 := by
  intro hc
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hc) 1 (by norm_num)
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htm : -t < 0 := by linarith
  have hdistp : dist t (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  have hdistm : dist (-t) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]
    dsimp [t]
    linarith
  have hp := hball hdistp
  have hm := hball hdistm
  have htri := dist_triangle (f t) (f 0) (f (-t))
  rw [dist_comm (f 0) (f (-t))] at htri
  have hab : dist (f t) (f (-t)) < 2 := by linarith
  obtain ⟨hap, hrp⟩ := (tripod_positive_minimizer t ht (f t)).mp (hf t)
  obtain ⟨ham, hrm⟩ := (tripod_negative_minimizer (-t) htm (f (-t))).mp (hf (-t))
  simp only [dist_eq_starDist, starDist, hap, ham, hrp, hrm] at hab
  norm_num at hab
  linarith

theorem negative_witness_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (j : ι) (a : Fin 3) :
    moment w (negativeWitnessData j) a = if a = 0 then w j else -w j := by
  by_cases ha : a = 0
  · simp [moment, negativeWitnessData, ha, mul_ite]
  · simp [moment, negativeWitnessData, ha, mul_ite, mul_neg]

theorem any_negative_weight_nonunique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hW : 0 < mass w) (j : ι) (hj : w j < 0) :
    ∃ (v : ι → Star (Fin 3)) (x y : Star (Fin 3)),
      IsMinimizer w v x ∧ IsMinimizer w v y ∧ 0 < starDist x y := by
  let v := negativeWitnessData j
  let r := -w j / mass w
  have hp : 0 < -w j := neg_pos.mpr hj
  have hr : 0 < r := div_pos hp hW
  have hmax : ∀ a : Fin 3, positiveMoment w v a ≤ -w j := by
    intro a
    dsimp only [positiveMoment, v]
    rw [negative_witness_moment]
    by_cases ha : a = 0
    · rw [if_pos ha, max_eq_left hj.le]
      exact hp.le
    · rw [if_neg ha, max_eq_right hp.le]
  have hmin (a : Fin 3) (ha : a ≠ 0) :
      IsMinimizer w v (⟨a, r, hr.le⟩ : Star (Fin 3)) := by
    have hm : positiveMoment w v a = -w j := by
      dsimp only [positiveMoment, v]
      rw [negative_witness_moment, if_neg ha, max_eq_right hp.le]
    rw [minimizer_iff _ _ hW]
    change r = positiveMoment w v a / mass w ∧
      ∀ b, positiveMoment w v b ≤ positiveMoment w v a
    rw [hm]
    exact ⟨rfl, hmax⟩
  refine ⟨v, ⟨1, r, hr.le⟩, ⟨2, r, hr.le⟩,
    hmin 1 (by decide), hmin 2 (by decide), ?_⟩
  change 0 < r + r
  exact add_pos hr hr

end SignedStar
