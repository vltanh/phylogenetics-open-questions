import PairwiseInformation.Fibre

namespace PairwiseInformation

theorem pairwise_sufficient_iff {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (l : Θ → LogProfile) :
    PairwiseSufficient n l ↔ ∀ θ η, contrast (l θ) = contrast (l η) := by
  constructor
  · intro hs θ η
    let x : Counts := ⟨n-3, 1, 1, 1, 0⟩
    let y : Counts := ⟨n-2, 0, 0, 0, 2⟩
    have hx : x.total = n := by dsimp [x, Counts.total]; omega
    have hxy : SameSummary x y := by
      dsimp [SameSummary, Counts.total, Counts.d12, Counts.d13, Counts.d23, x, y]
      omega
    have hd : (y.same : ℝ) - x.same = 1 := by
      have h : y.same = x.same + 1 := by dsimp [x, y]; omega
      rw [h]
      push_cast
      ring
    have hθ := score_difference hxy (l θ)
    have hη := score_difference hxy (l η)
    rw [hd, one_mul] at hθ hη
    have h := hs θ η x y hx hxy
    linarith
  · intro hc θ η x y _ hxy
    have hθ := score_difference hxy (l θ)
    have hη := score_difference hxy (l η)
    rw [hc θ η] at hθ
    linarith

theorem small_sample_sufficient {Θ : Type*} (n : ℕ) (hn : n < 3)
    (l : Θ → LogProfile) : PairwiseSufficient n l := by
  intro θ η x y hx hxy
  have h := small_sample_injective hxy (by omega)
  subst y
  rfl

theorem pairwise_sufficient_iff_odds {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (p : Θ → Fin 5 → ℝ) (hp : ∀ θ i, 0 < p θ i) :
    PairwiseSufficient n (fun θ => logProfile (p θ)) ↔
      ∀ θ η, odds (p θ) = odds (p η) := by
  have ho : ∀ θ, 0 < odds (p θ) := by
    intro θ
    unfold odds
    exact div_pos (mul_pos (hp θ 0) (pow_pos (hp θ 4) 2))
      (mul_pos (mul_pos (hp θ 1) (hp θ 2)) (hp θ 3))
  rw [pairwise_sufficient_iff n hn]
  simp_rw [log_contrast_eq_log_odds _ (hp _)]
  constructor
  · intro h θ η
    exact Real.log_injOn_pos (ho θ) (ho η) (h θ η)
  · intro h θ η
    rw [h θ η]

theorem likelihood_ratio_difference {x y : Counts} (h : SameSummary x y)
    (l m : LogProfile) :
    (score l y - score m y) - (score l x - score m x) =
      ((y.same : ℝ) - x.same) * (contrast l - contrast m) := by
  have hl := score_difference h l
  have hm := score_difference h m
  nlinarith

theorem coefficient_pos (c : Counts) : 0 < coefficient c := by
  unfold coefficient
  exact div_pos (by exact_mod_cast Nat.factorial_pos c.total)
    (by positivity)

theorem weight_pos (l : LogProfile) (c : Counts) : 0 < weight l c := by
  exact mul_pos (coefficient_pos c) (Real.exp_pos _)

theorem weight_factorization {x y : Counts} (h : SameSummary x y) (l : LogProfile) :
    weight l y =
      (coefficient y * Real.exp (((y.same : ℝ) - x.same) * contrast l)) *
        Real.exp (score l x) := by
  have hs := score_difference h l
  have he : score l y = ((y.same : ℝ) - x.same) * contrast l + score l x := by
    linarith
  unfold weight
  rw [he, Real.exp_add]
  ring

/-- Exact conditional law on any nonempty collection in a single pairwise fibre.
For the entire fibre this is the information discarded by the pairwise counts. -/
theorem conditional_weight_formula (s : Finset Counts) (x y : Counts)
    (hy : SameSummary x y) (hs : ∀ z ∈ s, SameSummary x z) (l : LogProfile) :
    weight l y / (∑ z ∈ s, weight l z) =
      (coefficient y * Real.exp (((y.same : ℝ) - x.same) * contrast l)) /
      (∑ z ∈ s, coefficient z * Real.exp (((z.same : ℝ) - x.same) * contrast l)) := by
  have hsum : (∑ z ∈ s, weight l z) =
      (∑ z ∈ s, coefficient z * Real.exp (((z.same : ℝ) - x.same) * contrast l)) *
        Real.exp (score l x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun z hz => weight_factorization (hs z hz) l)
  rw [weight_factorization hy l, hsum]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos _))

end PairwiseInformation
