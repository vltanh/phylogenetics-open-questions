import Distique.Defs
namespace Distique
noncomputable section

lemma exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 := by
  simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)

lemma denominator_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 3 - 2 * Real.exp (-x) := by
  have := exp_neg_le_one hx
  linarith

lemma f_zero : f 0 = 0 := by norm_num [f]

lemma f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  apply Real.log_nonneg
  have := exp_neg_le_one hx
  linarith

/-- The original MSC probability formula is the actual transformation used here. -/
theorem transformed_eq_neg_log (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    transformed b x = -Real.log (mscProbability b x) := by
  cases b
  · simp only [transformed, mscProbability, Bool.false_eq_true, ↓reduceIte, beta]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num : (3 : ℝ) ≠ 0), Real.log_exp]
    ring
  · have hp := denominator_pos hx
    have he : 1 - (2/3 : ℝ) * Real.exp (-x) = (3 - 2*Real.exp (-x))/3 := by ring
    simp only [transformed, mscProbability, ↓reduceIte, beta, f, he]
    rw [Real.log_div (ne_of_gt hp) (by norm_num : (3 : ℝ) ≠ 0)]
    ring

/-- Elementary proof of the uniform slope bound; no differentiability oracle. -/
theorem f_increment {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    0 ≤ f (x+h)-f x ∧ f (x+h)-f x ≤ 2*h := by
  have hxpos := denominator_pos hx
  have hypos := denominator_pos (add_nonneg hx hh)
  have hA := Real.exp_pos (-x)
  have hAle := exp_neg_le_one hx
  have hB := Real.exp_pos (-h)
  have hBle := exp_neg_le_one hh
  have hBlower : 1-h ≤ Real.exp (-h) := by
    have := Real.add_one_le_exp (-h)
    linarith
  have hmul : Real.exp (-(x+h)) = Real.exp (-x) * Real.exp (-h) := by
    rw [neg_add, Real.exp_add]
  have hmono : 3 - 2*Real.exp (-x) ≤ 3 - 2*Real.exp (-(x+h)) := by
    rw [hmul]
    nlinarith
  have hlogmono := Real.log_le_log hxpos hmono
  have hrpos : 0 < (3-2*Real.exp (-(x+h)))/(3-2*Real.exp (-x)) :=
    div_pos hypos hxpos
  have hlog := Real.log_le_sub_one_of_pos hrpos
  have hdiff : f (x+h)-f x =
      Real.log ((3-2*Real.exp (-(x+h)))/(3-2*Real.exp (-x))) := by
    rw [Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)]
    rfl
  constructor
  · exact sub_nonneg.mpr hlogmono
  · rw [hdiff]
    apply le_trans hlog
    have hden : 1 ≤ 3-2*Real.exp (-x) := by linarith
    have hchange :
        (3-2*Real.exp (-(x+h))) - (3-2*Real.exp (-x)) ≤ 2*h := by
      rw [hmul]
      have hc : 0 ≤ 1-Real.exp (-h) := by linarith
      have : Real.exp (-x)*(1-Real.exp (-h)) ≤ h := by
        calc
          Real.exp (-x)*(1-Real.exp (-h)) ≤ 1-Real.exp (-h) := by nlinarith
          _ ≤ h := by linarith
      nlinarith
    have hscale : 2*h ≤ 2*h*(3-2*Real.exp (-x)) := by nlinarith
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hxpos).2
    nlinarith

/-- Both branches have slope in absolute value at most two, including length zero. -/
theorem transformed_increment (b : Bool) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    |transformed b (x+h)-transformed b x| ≤ 2*h := by
  cases b
  · simp only [transformed, Bool.false_eq_true, ↓reduceIte]
    rw [show beta+(x+h)-(beta+x)=h by ring, abs_of_nonneg hh]
    linarith
  · have hf := f_increment hx hh
    simp only [transformed, ↓reduceIte]
    rw [show beta-f (x+h)-(beta-f x)= -(f (x+h)-f x) by ring,
      abs_neg, abs_of_nonneg hf.1]
    exact hf.2

end
end Distique
