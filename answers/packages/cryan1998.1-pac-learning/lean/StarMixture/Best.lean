module
public import StarMixture.Law
@[expose] public noncomputable section
namespace StarMixture

theorem best (c : ℝ) (l : 0 ≤ c) (u : c < 2) :
    ∃ p q : Bool → ℝ, probability p ∧ probability q ∧ supported p q ∧
      c * relative p q < full p q ^ 2 := by
  let t := (2-c)/4
  have a : 0 < t := by unfold t; linarith
  have b : t ≤ 1/2 := by unfold t; linarith
  have d : 0 < 1-t := by linarith
  have e : 0 < 1+t := by linarith
  have k : c < 2*(1-t^2) := by
    have v : c = 2-4*t := by unfold t; ring
    nlinarith
  have w : 0 < 1-t^2 := by linarith
  let p : Bool → ℝ := fun _ => 1/2
  let q : Bool → ℝ := fun i => if i then (1+t)/2 else (1-t)/2
  have n (i : Bool) : 0 < q i := by unfold q; split <;> positivity
  have pp : probability p := ⟨fun _ => by norm_num [p],by norm_num [Fintype.sum_bool,p]⟩
  have qq : probability q := ⟨fun i => (n i).le,by rw [Fintype.sum_bool]; simp [q]; ring⟩
  have support : supported p q := fun i _ => n i
  refine ⟨p,q,pp,qq,support,?_⟩
  have f : full p q = t := by
    rw [full,Fintype.sum_bool]
    have s₁ : p true - q true = -(t/2) := by simp [p,q]; ring
    have s₂ : p false - q false = t/2 := by simp [p,q]; ring
    rw [s₁,s₂,abs_neg,abs_of_pos (by positivity)]
    ring
  have r₁ : p true / q true = (1+t)⁻¹ := by
    simp [p,q]
    field_simp
  have r₂ : p false / q false = (1-t)⁻¹ := by
    simp [p,q]
    field_simp
  have g : 2*relative p q = -Real.log (1-t^2) := by
    rw [relative,Fintype.sum_bool,r₁,r₂,Real.log_inv,Real.log_inv,
      show 1-t^2 = (1+t)*(1-t) by ring,Real.log_mul e.ne' d.ne']
    unfold p
    ring
  have v := Real.one_sub_inv_le_log_of_pos w
  have h : 2*(1-t^2)*relative p q ≤ t^2 := by
    have y := mul_le_mul_of_nonneg_left v w.le
    rw [mul_sub,mul_inv_cancel₀ w.ne'] at y
    rw [mul_right_comm,show 2*relative p q = -Real.log (1-t^2) from g]
    linarith
  have p0 : 0 < relative p q := by
    have m := pinsker p q pp qq support
    rw [f] at m
    linarith [sq_pos_of_pos a]
  rw [f]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right k p0) h

end StarMixture
