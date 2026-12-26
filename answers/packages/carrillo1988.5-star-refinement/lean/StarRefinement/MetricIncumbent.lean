module
public import StarRefinement.MetricColumns
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem star_average (d : Price α) (hd : good d) (w : Fin k → List α) :
    (∑ i,starSum d w i) = 2*lower d w := by
  exact ordered_pair_sum (fun i j => distance d (w i) (w j))
    (fun i j => distance_symm d hd (w i) (w j)) (fun i => distance_self d hd (w i))

theorem lower_optimum (d : Price α) (hd : good d) (w : Fin k → List α) :
    lower d w ≤ optimum d (fun _ => 1) w := by
  obtain ⟨A,legal,score,best⟩ := optimum_attained d (fun _ => 1) w
  rw [← score,cost_pair_sum d hd]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases less : i < j
  · simp only [if_pos less]
    exact distance_le_pairCost d (w i) (w j) (proj A i j) (proj_legal A w legal i j)
  · simp only [if_neg less,le_refl]

/-- Manuscript theorem `ratio`, in the original concrete alignment model. -/
theorem metric_incumbent_core (d : Price α) (hd : metric d) (w : Fin k → List α)
    (hk : 2 ≤ k) (c : Fin k) (center : ∀ i, starSum d w c ≤ starSum d w i)
    (A : Aln α k) (spokes : optimalSpokes d w c A) :
    (k : ℝ)*cost d (fun _ => 1) A ≤ 2*((k : ℝ)-1)*lower d w ∧
      lower d w ≤ optimum d (fun _ => 1) w := by
  refine ⟨?_,lower_optimum d hd.1 w⟩
  have bound := cost_star_bound d hd A c
  simp_rw [spokes.2] at bound
  have average := Finset.sum_le_sum (s := Finset.univ) (fun i _ => center i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at average
  rw [star_average d hd.1 w] at average
  have nonnegK : (0:ℝ) ≤ k := by positivity
  have nonnegKm : (0:ℝ) ≤ (k:ℝ)-1 := by
    have z : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  change cost d (fun _ => 1) A ≤ ((k:ℝ)-1)*starSum d w c at bound
  have first := mul_le_mul_of_nonneg_left bound nonnegK
  have second := mul_le_mul_of_nonneg_left average nonnegKm
  nlinarith

end StarRefinement
