import PosteriorEdge.Core

noncomputable section
namespace PosteriorEdge
open scoped BigOperators

theorem denominator_correlations (r : Rates) (j : Fin 4) :
    denominatorC (r 0*r 1) (r 0*r 2) (r 1*r 2) j = denominator r j := by
  fin_cases j <;> norm_num [denominatorC,denominator,sign,rep,spin] <;> ring

theorem scaled_posterior_identity (r : Rates) (d : Vec4)
    (hr : ∀ i, r i ≠ 0) (hD : ∀ j, denominator r j ≠ 0) :
    scalePosterior (r 0*r 1) (r 0*r 2) (r 1*r 2) d =
      r 0*posteriorMean r d := by
  unfold scalePosterior posteriorMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [denominator_correlations]
  unfold rootMean
  field_simp [hr 0,hr 1,hr 2,hD j]
  unfold numerator
  ring

theorem rational_evaluation (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = rationalPearson (r 0*r 1) (r 0*r 2) (r 1*r 2) d := by
  rw [pearson_reduction r d hr]
  unfold rationalPearson
  rw [scaled_posterior_identity r d (fun i => ne_of_gt (hr i).1)
    (fun j => ne_of_gt (denominator_pos r hr j))]
  have h0 := ne_of_gt (hr 0).1
  have h1 := ne_of_gt (hr 1).1
  have h2 := ne_of_gt (hr 2).1
  have hs (i : Fin 3) : 1-(r i)^2 ≠ 0 := by nlinarith [(hr i).1,(hr i).2]
  simp [reducedPearson, Fin.sum_univ_succ]
  field_simp [h0,h1,h2,hs 0,hs 1,hs 2]
  <;> ring

end PosteriorEdge
