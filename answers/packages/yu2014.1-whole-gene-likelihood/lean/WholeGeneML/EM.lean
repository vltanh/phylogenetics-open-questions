module

public import WholeGeneML.Tangent

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {P : Type}

lemma step_probability (a b w x : ℝ) (f : 0 ≤ a) (g : 0 ≤ b) (l : 0 < w)
    (h : x ∈ Set.Ioo (0:ℝ) 1) :
    (a+w*x)/(a+b+w) ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨p,q⟩ := h
  constructor
  · positivity
  rw [div_lt_one (by positivity)]
  linarith [mul_lt_of_lt_one_right l q]

lemma log_bound (x y : ℝ) (p : 0 < x) (q : 0 < y) :
    (y-x)/y ≤ Real.log (y/x) := by
  have e := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at e
  rw [Real.log_div q.ne' p.ne',sub_div,div_self q.ne']
  linarith

lemma scalar_gain (a b w x y : ℝ) (f : 0 ≤ a) (g : 0 ≤ b) (l : 0 < w)
    (h : x ∈ Set.Ioo (0:ℝ) 1) (e : y = (a+w*x)/(a+b+w)) :
    w*(y-x)^2/(y*(1-y)) ≤ a * Real.log (y/x) + b * Real.log ((1-y)/(1-x)) := by
  have t := step_probability a b w x f g l h
  rw [←e] at t
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (log_bound _ _ h.1 t.1) f)
    (mul_le_mul_of_nonneg_left (log_bound _ _ (sub_pos.mpr h.2) (sub_pos.mpr t.2)) g))
  apply le_of_eq
  have p := t.1.ne'
  have q := (sub_pos.mpr t.2).ne'
  rw [eq_div_iff (by positivity)] at e
  field_simp
  linear_combination (y-x)*e

/-- `thm:ascent` One simultaneous damped update stays interior and gives an explicit likelihood improvement. -/
theorem Proof.ascent {P : Type} [Fintype P] (C : Circuit P) (x : P → ℝ) (w : ℝ)
    (h : interior x) (k : 0 < w) :
    interior (update C x w) ∧
    C.value x + ∑ i, penalty x (update C x w) w i ≤ C.value (update C x w) := by
  have a (i : P) : 0 ≤ heads C x i :=
    signal_nonneg C (inside h) (pulse_nonneg i) (fun _ => le_rfl)
  have b (i : P) : 0 ≤ tails C x i :=
    signal_nonneg C (inside h) (fun _ => le_rfl) (pulse_nonneg i)
  have t : interior (update C x w) :=
    fun i => step_probability _ _ _ _ (a i) (b i) k (h i)
  refine ⟨t,le_trans (add_le_add le_rfl ?_) (Proof.gain_lower C x _ h t)⟩
  rw [gain,Proof.signal_counts]
  exact sum_le_sum fun i _ => scalar_gain _ _ _ _ _ (a i) (b i) k (h i) rfl

/-- `cor:step` A changed update strictly improves the joint likelihood on the same topology. -/
theorem Proof.strict_step {P : Type} [Fintype P] (c : Candidate P)
    (x : P → ℝ) (w : ℝ) (h : interior x) (k : 0 < w) (e : update c.program x w ≠ x) :
    c.score x < c.score (update c.program x w) := by
  obtain ⟨p,t⟩ := Proof.ascent c.program x w h k
  rw [Proof.whole_value _ _ (positive_valid _ _ h),Proof.whole_value _ _ (positive_valid _ _ p)]
  apply lt_of_lt_of_le _ t
  refine lt_add_of_pos_right _ ?_
  obtain ⟨i,r⟩ := Function.ne_iff.mp e
  refine sum_pos' (fun j _ => div_nonneg (mul_nonneg k.le (sq_nonneg _))
    (mul_nonneg (p j).1.le (sub_nonneg.mpr (p j).2.le))) ⟨i,mem_univ _,?_⟩
  exact div_pos (mul_pos k (sq_pos_of_ne_zero (sub_ne_zero.mpr r)))
    (mul_pos (p i).1 (sub_pos.mpr (p i).2))

end
end WholeGeneML
