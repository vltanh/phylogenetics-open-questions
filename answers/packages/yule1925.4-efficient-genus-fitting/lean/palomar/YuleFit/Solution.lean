module
public import YuleFit.Main
public noncomputable section

namespace YuleFitChallenge
open YuleFit
open scoped BigOperators Interval Topology

theorem prob_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    0 < prob a θ k := by
  exact YuleFit.prob_positive a θ ha hb hθ k

theorem jac_algebra (a θ J1 J2 : ℝ) (ha : 0<a) :
    a^θ*(-J2)-J1*(-(a^θ)/a^2) = a^θ*(J1/a^2-J2) := by
  exact YuleFit.jac_algebra a θ J1 J2 ha

theorem jac_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) :
    0 < meanJac a θ := by
  exact YuleFit.jac_positive a θ ha hb

theorem rank_from_tail (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (h1 : dH a θ x y=0) (h3 : dC3 a θ x y=0) : x=0 ∧ y=0 := by
  exact YuleFit.rank_from_tail a θ x y ha hb hθ h1 h3

theorem affine_forces_coefficients (a θ x y c d : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (hh : ∀ k : ℕ, 1 ≤ k → dirScore a θ x y k = c+d*(k+1:ℝ)) :
    dH a θ x y=0 ∧ dC3 a θ x y=0 := by
  exact YuleFit.affine_forces_coefficients a θ x y c d ha hb hθ hh

theorem score_not_affine (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (c d : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ dirScore a θ x y k ≠ c+d*(k+1:ℝ) := by
  exact YuleFit.score_not_affine a θ x y ha hb hθ v c d

theorem information_strict (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (o b c : ℝ)
    (finiteMoment : Summable (fun k => prob a θ k * (fc a θ o b c x y k)^2)) :
    0 < ∑' k, prob a θ k * (fc a θ o b c x y k)^2 := by
  exact YuleFit.information_strict a θ x y ha hb hθ v o b c finiteMoment

theorem one_step_both_coordinates (t ρ A B D s h : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (det : A*D-B^2 ≠ 0) :
    let est := oneStep t ρ A B D s h
    0 < est.1 ∧ 0 < est.2 ∧
    A*(t*Real.log (est.1/t)) + B*(ρ*Real.log (est.2/ρ)) = s ∧
    B*(t*Real.log (est.1/t)) + D*(ρ*Real.log (est.2/ρ)) = h := by
  exact YuleFit.one_step_both_coordinates t ρ A B D s h ht hρ det

theorem mass_and_moments (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∑' k, prob a θ k)=1 ∧ prob a θ 0=singleton a θ ∧
    (∑' k : ℕ, (k+1:ℝ)*prob a θ k)=meanSize a θ := by
  exact YuleFit.mass_and_moments a θ ha hb hθ

theorem score_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => prob z θ k) (partialA a θ k) a ∧
    HasDerivAt (fun z => prob a z k) (partialShape a θ k) θ := by
  exact YuleFit.score_gradient a θ ha hb hθ k

theorem moment_range (f M : ℝ) (hf : 0<f) (hf1 : f<1) :
    ((∃ p : ℝ × ℝ, isMoment f M p) ↔
      1/f<M ∧ (f/(1-f)≤1 ∨ M<(f/(1-f))/(f/(1-f)-1))) ∧
    Set.Subsingleton {p | isMoment f M p} := by
  exact YuleFit.moment_range f M hf hf1

theorem residual_summable (a θ x y o b c : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Summable (fun k => prob a θ k * (fc a θ o b c x y k)^2) := by
  exact YuleFit.residual_summable a θ x y o b c ha hb hθ

theorem information_strict_model (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (v : x≠0 ∨ y≠0) (o b c : ℝ) :
    0 < ∑' k, prob a θ k * (fc a θ o b c x y k)^2 := by
  exact YuleFit.information_strict_model a θ x y ha hb hθ v o b c

theorem strict_information_order (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (information t ρ -
      (response t ρ).transpose * (summaryCov t ρ)⁻¹ * response t ρ).PosDef := by
  exact YuleFit.strict_information_order t ρ ht hρ

theorem strict_covariance (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    (oldCov t ρ - (information t ρ)⁻¹).PosDef := by
  exact YuleFit.strict_covariance t ρ ht hρ

theorem estimate_positive {n : ℕ} (w : Fin n → ℕ) :
    0<(estimate w).1 ∧ 0<(estimate w).2 := by
  exact YuleFit.estimate_positive w

theorem linear_expansion (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) (ε : ℝ) (hε : 0<ε) :
    Filter.Tendsto (fun n : ℕ => ∑' w : Fin n → ℕ,
      if ε < |contrastError t ρ v w - linearScore t ρ v w| then likelihood t ρ w else 0)
      Filter.atTop (nhds 0) := by
  exact YuleFit.linear_expansion t ρ ht hρ v ε hε

theorem efficient_one_step (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    Filter.Tendsto (fun n : ℕ =>
      ∑' w : Fin n → ℕ, (likelihood t ρ w : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt n *
          (v 0 * ((estimate w).1-t) + v 1 * ((estimate w).2-ρ))) : ℂ)))
      Filter.atTop (nhds (limitChar t ρ v : ℂ)) := by
  exact YuleFit.efficient_one_step t ρ ht hρ v

end YuleFitChallenge
