module

public import Bicomb.Model

@[expose] public noncomputable section

namespace Bicomb

/-- The entry at (i,j) is the probability of a specified labelled tree
whose root branches have i+1 and j+1 tips. -/
structure RootArray where
  w : ℕ → ℕ → ℝ
  base : w 0 0 = 1
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  down : ∀ i j, w i j =
    (2*(i:ℝ)+1) * w (i+1) j + (2*(j:ℝ)+1) * w i (j+1) + w 0 (i+j+1)

namespace RootArray

variable (p q : RootArray)

/-- Joint mass with a fixed cherry, on a specified survivor tree. -/
def joint (i j : ℕ) : ℝ :=
  (2*(i:ℝ)+1)*p.w (i+2) j + (2*(j:ℝ)+1)*p.w i (j+2) + p.w 1 (i+j+1)

/-- Compare a specified survivor of split (2,k+2) with one of split (1,k+3). -/
def test (k : ℕ) : Prop :=
  p.joint 1 (k+1) * p.w 0 (k+2) = p.joint 0 (k+2) * p.w 1 (k+1)

theorem three : p.w 0 1 = 1/3 := by
  have e := p.down 0 0
  norm_num [p.base, p.symm 1 0] at e
  linarith

theorem four : p.w 0 2 = (1 - 3*p.w 1 1)/12 := by
  have e := p.down 0 1
  norm_num [p.three] at e
  linarith

theorem five :
    p.w 0 3 = (1-5*p.w 1 1)/70 ∧ p.w 1 2 = (75*p.w 1 1-1)/420 := by
  have a := p.down 0 2
  have b := p.down 1 1
  norm_num [p.four, p.symm 2 1] at a b
  constructor <;> linarith

theorem six :
    p.w 1 3 = (1-5*p.w 1 1-560*p.w 0 4)/70 ∧
    p.w 2 2 = (225*p.w 1 1+16380*p.w 0 4-31)/1260 := by
  have a := p.down 0 3
  have b := p.down 1 2
  norm_num [p.five.1, p.five.2] at a b
  constructor <;> linarith

theorem seven :
    p.w 0 5 = (75*p.w 1 1+11340*p.w 0 4-13)/41580 ∧
    p.w 1 4 = (13-75*p.w 1 1-7182*p.w 0 4)/4158 ∧
    p.w 2 3 = (735*p.w 1 1+52920*p.w 0 4-101)/41580 := by
  have a := p.down 0 4
  have b := p.down 1 3
  have c := p.down 2 2
  norm_num [p.six.1, p.six.2, p.symm 3 2] at a b c
  constructor
  · linarith
  constructor <;> linarith

theorem eq_six (h : p.test 0) :
    45*(p.w 1 1)^2 + 10080*p.w 1 1*p.w 0 4 - 142*p.w 1 1 - 11760*p.w 0 4 + 21 = 0 := by
  norm_num [test,joint,p.symm 3 1,p.six.1,p.six.2,p.four] at h
  linear_combination 2520*h

theorem eq_seven (h : p.test 1) :
    765*(p.w 1 1)^2 + 90720*p.w 1 1*p.w 0 4 - 573*p.w 1 1 - 39312*p.w 0 4 + 70 = 0 := by
  norm_num [test,joint,p.symm 3 2,p.seven.1,p.seven.2.1,p.seven.2.2,p.five.1,p.five.2] at h
  linear_combination 436590*h

theorem dichotomy (a : p.test 0) (b : p.test 1) :
    p.w 1 1 = 1/15 ∨ p.w 1 1 = 1/12 := by
  have h : (12*p.w 1 1-1)*(15*p.w 1 1-1)*(60*p.w 1 1+7) = 0 := by
    linear_combination ((39312-90720*p.w 1 1)/336) * p.eq_six a +
      ((10080*p.w 1 1-11760)/336) * p.eq_seven b
  have e : 0 < 60*p.w 1 1+7 := by linarith [p.nonneg 1 1]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right e.ne') with h|h
  · right; linarith
  · left; linarith

end RootArray
end Bicomb
