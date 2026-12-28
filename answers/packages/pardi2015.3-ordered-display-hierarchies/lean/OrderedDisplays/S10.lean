module

public import OrderedDisplays.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace OrderedDisplays

theorem deconvolve_pair_law {L X : Type} [Fintype L] [Fintype X] [DecidableEq L]
    (E : Matrix X L ℝ) (left : Matrix L X ℝ) (h : left * E = 1)
    (J : Matrix L L ℝ) :
    left * (E * J * E.transpose) * left.transpose = J := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ← Matrix.transpose_mul,h,Matrix.transpose_one,Matrix.mul_one]

lemma one_switch (p q r s : ℝ) (k : ℕ) :
    covariance (figS10First p q r s) 0 k = p*(1-p) * r^k := by
  simp [figS10First,covariance,marginal,joint,switchJoint,leftMass]
  ring

lemma two_switches (p q r s : ℝ) (k : ℕ) :
    covariance (figS10Second p q r s) 0 k =
      p*(1-p)*q^2 * r^k + p^2*q*(1-q) * s^k + p*(1-p)*q*(1-q) * (r*s)^k := by
  simp [figS10Second,covariance,marginal,joint,switchJoint,leftMass,mul_pow]
  ring

lemma one_zero (p q r s : ℝ) : lagDet (figS10First p q r s) 0 = 0 := by
  simp only [lagDet,one_switch]
  ring

lemma two_pos {p q r s : ℝ} (h : Valid (figS10Second p q r s)) :
    0 < lagDet (figS10Second p q r s) 0 := by
  let A := p*(1-p)*q^2
  let B := p^2*q*(1-q)
  let C := p*(1-p)*q*(1-q)
  have h₁ := h.switch
  have h₂ := h.left.switch
  have hA : 0 < A := mul_pos (mul_pos h₁.1 h₁.flip.1) (sq_pos_of_pos h₂.1)
  have hB : 0 < B := mul_pos (mul_pos (sq_pos_of_pos h₁.1) h₂.1) h₂.flip.1
  have hC : 0 < C := mul_pos (mul_pos (mul_pos h₁.1 h₁.flip.1) h₂.1) h₂.flip.1
  have hn : r - r*s ≠ 0 := by
    have hu := lt_of_le_of_lt (le_abs_self s) h₂.2.2.2.1
    simpa only [mul_sub,mul_one] using mul_ne_zero h₁.ne (sub_pos.mpr hu).ne'
  have eq : lagDet (figS10Second p q r s) 0 =
      A*B*(r-s)^2 + A*C*(r-r*s)^2 + B*C*(s-r*s)^2 := by
    simp only [lagDet,two_switches]
    change (A*r^0+B*s^0+C*(r*s)^0)*(A*r^2+B*s^2+C*(r*s)^2)
      - (A*r^1+B*s^1+C*(r*s)^1)^2 = _
    ring
  rw [eq]
  positivity

lemma S10_mass (p q r s r' s' : ℝ) (hp : 1-(1-p)*(1-q) ≠ 0) (i : Fin 3) :
    marginal i (figS10First p q r s) =
      marginal i (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) r' s') := by
  fin_cases i <;> norm_num [figS10First,figS10Second,marginal] <;> field_simp
  ring

theorem figure_S10_lag_separation (p q rho sigma rho' sigma' : ℝ)
    (h₁ : Valid (figS10First p q rho sigma))
    (h₂ : Valid (figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma')) :
    let s := figS10First p q rho sigma
    let t := figS10Second (1-(1-p)*(1-q)) (p/(1-(1-p)*(1-q))) rho' sigma'
    (∀ i, marginal i s = marginal i t) ∧
      lagDet s 0 = 0 ∧ 0 < lagDet t 0 := by
  have h : 0 < 1-(1-p)*(1-q) := by
    have h' := mul_lt_of_lt_one_left h₁.right.switch.flip.1 h₁.switch.flip.2.1
    exact sub_pos.mpr (h'.trans h₁.right.switch.flip.2.1)
  exact ⟨S10_mass _ _ _ _ _ _ h.ne',one_zero _ _ _ _,two_pos h₂⟩

theorem lag_one_collision :
    let u := figS10First (1/3) (1/2) (1/2) (3/5)
    let v := figS10Second (2/3) (1/2) (1/2) (3/5)
    Valid u ∧ Valid v ∧ PositiveHold u ∧ PositiveHold v ∧
    (∀ i, marginal i u = marginal i v) ∧
    (∀ i j, joint 1 i j u = joint 1 i j v) ∧ ¬ Same u v := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [figS10First,Valid,labels,Parameters]
  · norm_num [figS10Second,Valid,labels,Parameters]
  · norm_num [figS10First,PositiveHold]
  · norm_num [figS10Second,PositiveHold]
  · intro i
    fin_cases i <;> norm_num [figS10First,figS10Second,marginal]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [figS10First,figS10Second,joint,marginal,
      switchJoint,leftMass]
  · intro h
    unfold figS10First figS10Second at h
    generalize (1/3 : ℝ) = p at h
    generalize (2/3 : ℝ) = q at h
    cases h with
    | keep _ _ ha _ => cases ha
    | swap _ _ ha _ => cases ha

end OrderedDisplays
