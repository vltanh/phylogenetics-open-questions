module

public import LinkedNetwork.Pair

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {β r s : ℝ}

lemma scale_pos (hβ : 0 < β) (hr : 0 ≤ r) : 0 < scalePair β r := by
  unfold scalePair
  positivity

lemma half_factor (hβ : 0 < β) (hr : 0 ≤ r) :
    (1:ℝ)/2 ≤ 1-(3+β)/scalePair β r := by
  have e : (3+β)/scalePair β r ≤ 1/2 := by
    rw [div_le_iff₀ (scale_pos hβ hr)]
    unfold scalePair
    nlinarith
  linarith

lemma denominator_pos (hβ : 0 < β) (hr : 0 ≤ r) : 0 < denominator β r := by
  unfold denominator
  have h : 0 < 1-(3+β)/scalePair β r := by linarith [half_factor hβ hr]
  positivity

/-- `lem:balance` The reduced two-site first-event equations force the joint Laplace moment. -/
theorem Proof.balance {β r a b c : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (h : pairBalance β r a b c) : a = joint β r := by
  obtain ⟨e,f,g⟩ := h
  have u : scalePair β r * (1+2*β+2*r) * a - 2*r*(3+β)*a =
      scalePair β r + 2*r*(6+2*β+r)*marginal β := by
    unfold scalePair
    linear_combination ((3+2*β)*(3+β)+r*(1+β))*e + 2*r*(3+β)*f + r^2*g
  have hs := (scale_pos hβ hr).ne'
  have hd := (denominator_pos hβ hr).ne'
  apply mul_left_cancel₀ (mul_ne_zero hs hd)
  calc
    _ = scalePair β r * (1+2*β+2*r) * a - 2*r*(3+β)*a := by
      unfold denominator
      field_simp
      ring
    _ = _ := u
    _ = _ := by
      unfold joint
      rw [show scalePair β r * denominator β r *
            (marginal β ^ 2 * (1 + β ^ 2 / denominator β r)) =
          marginal β ^ 2 * scalePair β r * (denominator β r + β ^ 2) by field_simp]
      unfold denominator marginal
      field_simp
      unfold scalePair
      ring

lemma denominator_inc (hβ : 0 < β) (hr : 0 ≤ r) (e : r < s) :
    denominator β r < denominator β s := by
  have m : scalePair β r ≤ scalePair β s := by
    unfold scalePair
    exact add_le_add_right (mul_le_mul_of_nonneg_right e.le (by positivity)) _
  have a := sub_le_sub_left (div_le_div_of_nonneg_left
    (show 0 ≤ 3+β from by positivity) (scale_pos hβ hr) m) 1
  unfold denominator
  have q := half_factor hβ hr
  nlinarith

/-- `thm:linkage` The constant alignment probability strictly decreases with the crossover rate and exceeds its independent-site value. -/
theorem Proof.linkage {β r s : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) (e : r < s) :
    ((1+3*marginal β)/16)^2 < constantPair β s ∧
    constantPair β s < constantPair β r ∧
    joint β s - (marginal β)^2 ≤ (marginal β)^2 * β^2 / (1+2*β+s) := by
  have hs := hr.trans e.le
  have t := denominator_pos hβ hs
  have z : 0 < marginal β := by unfold marginal; positivity
  have a : (marginal β)^2 < joint β s := by
    unfold joint
    nlinarith [mul_pos (pow_pos z 2) (div_pos (pow_pos hβ 2) t)]
  have b : joint β s < joint β r := by
    unfold joint
    exact mul_lt_mul_of_pos_left (add_lt_add_right
      (div_lt_div_of_pos_left (pow_pos hβ 2) (denominator_pos hβ hr)
        (denominator_inc hβ hr e)) _) (pow_pos z 2)
  unfold constantPair
  refine ⟨by linarith, by linarith,?_⟩
  have h : 1+2*β+s ≤ denominator β s := by
    unfold denominator
    nlinarith [half_factor hβ hs]
  unfold joint
  rw [mul_add,mul_one,add_sub_cancel_left,mul_div_assoc']
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

/-- `ex:pair` At refresh rate one half the linked, crossover and independent probabilities are distinct. -/
theorem Proof.pair_values :
    constantPair 1 0 = 7/256 ∧ constantPair 1 1 = 229/8704 ∧
    ((1+3*marginal 1)/16)^2 = 25/1024 := by
  norm_num [constantPair,joint,marginal,denominator,scalePair]

end
end LinkedNetwork
