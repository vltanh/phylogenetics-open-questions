module

public import SignedStar.Selector

@[expose] public section

namespace SignedStarChallenge
open SignedStar
variable {α : Type*} [DecidableEq α] {ι : Type*} [Fintype ι]

theorem objective_expansion (w : ι → ℝ) (v : ι → SignedStar.Star α) (x : SignedStar.Star α) :
    objective w v x = mass w * x.radius ^ 2 -
      2 * moment w v x.ray * x.radius + constant w v := by
  exact SignedStar.objective_expansion w v x

theorem candidate_value (w : ι → ℝ) (v : ι → SignedStar.Star α) (a : α)
    (hW : 0 < mass w) :
    objective w v (candidate w v a hW) =
      constant w v - (positiveMoment w v a)^2 / mass w := by
  exact SignedStar.candidate_value w v a hW

theorem minimizer_iff (w : ι → ℝ) (v : ι → SignedStar.Star α) (hW : 0 < mass w)
    (x : SignedStar.Star α) :
    IsMinimizer w v x ↔
      x.radius = positiveMoment w v x.ray / mass w ∧
        ∀ a, positiveMoment w v a ≤ positiveMoment w v x.ray := by
  exact SignedStar.minimizer_iff w v hW x

theorem exists_minimizer [Fintype α] [Nonempty α] (w : ι → ℝ)
    (v : ι → SignedStar.Star α) (hW : 0 < mass w) : ∃ x, IsMinimizer w v x := by
  exact SignedStar.exists_minimizer w v hW

theorem unique_ray_minimizer_iff (w : ι → ℝ) (v : ι → SignedStar.Star α)
    (hW : 0 < mass w) (a : α) (ha : 0 < moment w v a)
    (hstrict : ∀ b, b ≠ a → moment w v b < moment w v a) (x : SignedStar.Star α) :
    IsMinimizer w v x ↔ x.ray = a ∧ x.radius = moment w v a / mass w := by
  exact SignedStar.unique_ray_minimizer_iff w v hW a ha hstrict x

theorem zero_mass_minimizer_iff (w : ι → ℝ) (v : ι → SignedStar.Star α)
    (hW : mass w = 0) (x : SignedStar.Star α) :
    IsMinimizer w v x ↔ (∀ a, moment w v a ≤ 0) ∧
      moment w v x.ray * x.radius = 0 := by
  exact SignedStar.zero_mass_minimizer_iff w v hW x

theorem negative_mass_no_minimizer (w : ι → ℝ) (v : ι → SignedStar.Star α)
    (hW : mass w < 0) (x : SignedStar.Star α) : ¬ IsMinimizer w v x := by
  exact SignedStar.negative_mass_no_minimizer w v hW x

theorem tripod_positive_minimizer (t : ℝ) (ht : 0 < t) (x : SignedStar.Star (Fin 3)) :
    IsMinimizer (tripodWeights t) tripodData x ↔
      x.ray = 1 ∧ x.radius = 1 + 2*t := by
  exact SignedStar.tripod_positive_minimizer t ht x

theorem tripod_negative_minimizer (t : ℝ) (ht : t < 0) (x : SignedStar.Star (Fin 3)) :
    IsMinimizer (tripodWeights t) tripodData x ↔
      x.ray = 2 ∧ x.radius = 1 - 2*t := by
  exact SignedStar.tripod_negative_minimizer t ht x

theorem tripod_zero_minimizer (x : SignedStar.Star (Fin 3)) :
    IsMinimizer (tripodWeights 0) tripodData x ↔
      (x.ray = 1 ∨ x.ray = 2) ∧ x.radius = 1 := by
  exact SignedStar.tripod_zero_minimizer x

theorem no_continuous_selector (f : ℝ → SignedStar.Star (Fin 3))
    (hf : ∀ t, IsMinimizer (tripodWeights t) tripodData (f t)) :
    ¬ ContinuousAt f 0 := by
  exact SignedStar.no_continuous_selector f hf

theorem any_negative_weight_nonunique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hW : 0 < mass w) (j : ι) (hj : w j < 0) :
    ∃ (v : ι → SignedStar.Star (Fin 3)) (x y : SignedStar.Star (Fin 3)),
      IsMinimizer w v x ∧ IsMinimizer w v y ∧ 0 < starDist x y := by
  exact SignedStar.any_negative_weight_nonunique w hW j hj

end SignedStarChallenge
