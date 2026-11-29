import ContinuousEDPL.Main

open scoped BigOperators
open ContinuousEDPL
namespace ContinuousEDPLChallenge

variable {E I : Type*} [Fintype E] [Fintype I]

lemma pairIntegral_formula (a b : Shape) :
    pairIntegral a b =
      distalFlag a + distalFlag b - 2*distalFlag a*distalFlag b +
      (uniformFlag a+uniformFlag b)/2 -
      (uniformFlag a*distalFlag b+distalFlag a*uniformFlag b) -
      (2/3)*uniformFlag a*uniformFlag b := by
  exact ContinuousEDPL.pairIntegral_formula a b

theorem expectedDistance_formula (length : E → ℝ) (shape : E → I → Shape)
    (w : I → ℝ) (hw : ∑ i, w i = 1) :
    expectedDistance length shape w =
      ∑ e, length e * contribution (distalMass (shape e) w) (uniformMass (shape e) w) := by
  exact ContinuousEDPL.expectedDistance_formula length shape w hw

theorem midpoint_correction (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ) :
    expectedDistance length shape w = midpointDistance length shape w +
      (1/3)*∑ e, length e*(uniformMass (shape e) w)^2 := by
  exact ContinuousEDPL.midpoint_correction length shape w

theorem contribution_nonnegative (b m : ℝ) (hb : 0≤b) (hm : 0≤m) (ht : b+m≤1) :
    0≤contribution b m := by
  exact ContinuousEDPL.contribution_nonnegative b m hb hm ht

theorem midpoint_error_bound (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ)
    (h : ℝ) (hh : 0≤h) (hl : ∀ e, 0≤length e ∧ length e≤h)
    (hm : ∀ e, 0≤uniformMass (shape e) w)
    (ht : ∑ e, uniformMass (shape e) w ≤ 1) :
    0 ≤ expectedDistance length shape w - midpointDistance length shape w ∧
    expectedDistance length shape w - midpointDistance length shape w ≤ h/3 := by
  exact ContinuousEDPL.midpoint_error_bound length shape w h hh hl hm ht

theorem normalized_error_bound (length : E → ℝ) (shape : E → I → Shape) (w : I → ℝ)
    (h L : ℝ) (hh : 0≤h) (hL : 0<L) (hl : ∀ e, 0≤length e ∧ length e≤h)
    (hm : ∀ e, 0≤uniformMass (shape e) w)
    (ht : ∑ e, uniformMass (shape e) w ≤ 1) :
    0 ≤ expectedDistance length shape w/L - midpointDistance length shape w/L ∧
    expectedDistance length shape w/L - midpointDistance length shape w/L ≤ h/(3*L) := by
  exact ContinuousEDPL.normalized_error_bound length shape w h L hh hL hl hm ht

theorem single_segment_exact (length : ℝ) :
    expectedDistance (fun _ : Unit => length) (fun (_ : Unit) (_ : Unit) => Shape.uniform)
        (fun _ : Unit => (1:ℝ)) = length/3 ∧
    midpointDistance (fun _ : Unit => length) (fun (_ : Unit) (_ : Unit) => Shape.uniform)
        (fun _ : Unit => (1:ℝ)) = 0 := by
  exact ContinuousEDPL.single_segment_exact length

end ContinuousEDPLChallenge
