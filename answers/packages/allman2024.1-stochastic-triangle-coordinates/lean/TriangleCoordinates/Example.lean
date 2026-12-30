module

public import TriangleCoordinates.Main

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem example_range (r : ℝ) :
    let o : Coordinates := ⟨7/18,20/27,1/2,2/3,68/135,3/10⟩
    Feasible o r ↔ r = 2/15 ∨ (4/15 ≤ r ∧ r < 1/3) := by
  intro o
  have ho : Basic o := by norm_num [o,Basic,delta]
  have h₁ : r*P o r*U o r - delta o*H₁ o r =
      (15*r-4)*(15*r-2)*(45*r^2+6*r+2)/1093500 := by
    unfold P H₁ U V delta
    simp only [o]
    ring
  have h₂ : P o r*V o r*delta o - r*H₂ o r =
      (15*r-2)*(15*r-1)*(45*r^2+6*r+2)/546750 := by
    unfold P H₂ U V delta
    simp only [o]
    ring
  constructor
  · intro h
    obtain ⟨a,b,_,_,_,c,_,d⟩ := (feasible_signs o r ho).mp h
    norm_num [o,delta] at a b
    rw [h₁] at c
    rw [h₂] at d
    have hr : 0 < r := by linarith
    have hpos : 0 < 45*r^2+6*r+2 := by positivity
    have ge : 0 ≤ 15*r-2 := by
      by_contra! hn
      have hneg := div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (show 0 < 15*r-1 by linarith))
          hpos) (show (0 : ℝ) < 546750 by norm_num)
      exact d.not_gt hneg
    rcases ge.eq_or_lt with he|he
    · left
      linarith
    · right
      refine ⟨?_,by linarith⟩
      by_contra! hn
      have hneg := div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (show 15*r-4 < 0 by linarith) he)
          hpos) (show (0 : ℝ) < 1093500 by norm_num)
      exact c.not_gt hneg
  · rintro (rfl|⟨a,b⟩)
    · exact noninterval_example.2.1
    rw [feasible_signs _ _ ho,h₁,h₂]
    have hr : 0 < r := by linarith
    have hf : 0 ≤ 15*r-4 := by linarith
    have hg : 0 ≤ 15*r-2 := by linarith
    have hh : 0 ≤ 15*r-1 := by linarith
    refine ⟨?_,?_,?_,?_,?_,by positivity,?_,by positivity⟩
    · norm_num [o,delta]
      linarith
    · norm_num [o]
      linarith
    · norm_num [o,P,V,U,delta]
      nlinarith
    · norm_num [o,P,V,U,delta]
      nlinarith
    · norm_num [o,H₁,V,U,delta]
      nlinarith [show 0 < r^3 by positivity]
    · have hsq : r^2 < 1/9 := by nlinarith
      have hcb : r^3 < 1/27 := by nlinarith [mul_lt_mul_of_pos_right hsq hr]
      norm_num [o,H₂,V,U,delta]
      nlinarith

end

end TriangleCoordinates
