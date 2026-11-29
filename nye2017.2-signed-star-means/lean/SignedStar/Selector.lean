module

public import SignedStar.Main

@[expose] public section

namespace SignedStar

def tripodData (i : Fin 3) : Star (Fin 3) := ⟨i, 1, by norm_num⟩

def tripodWeights (t : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then -1 else if i = 1 then 1 + t else 1 - t

@[simp] theorem tripod_mass (t : ℝ) : mass (tripodWeights t) = 1 := by
  norm_num [mass, tripodWeights, Fin.sum_univ_succ]
  ring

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
    fin_cases b <;> norm_num [tripod_moment] at hb ⊢ <;> linarith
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
    fin_cases b <;> norm_num [tripod_moment] at hb ⊢ <;> linarith
  rw [unique_ray_minimizer_iff _ _ hW 2 hp hs, tripod_moment, tripod_mass]
  norm_num

theorem tripod_zero_minimizer (x : Star (Fin 3)) :
    IsMinimizer (tripodWeights 0) tripodData x ↔
      (x.ray = 1 ∨ x.ray = 2) ∧ x.radius = 1 := by
  have hW : 0 < mass (tripodWeights 0) := by rw [tripod_mass]; norm_num
  rw [minimizer_iff _ _ hW]
  rcases x with ⟨a, r, hr⟩
  fin_cases a
  · norm_num [positiveMoment, tripod_moment, tripod_mass]
    intro _ h
    have hc := h 1
    norm_num at hc
  · simp only [positiveMoment, tripod_moment, tripod_mass]
    norm_num
    intro _ a
    fin_cases a <;> norm_num
  · simp only [positiveMoment, tripod_moment, tripod_mass]
    norm_num
    intro _ a
    fin_cases a <;> norm_num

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

end SignedStar
