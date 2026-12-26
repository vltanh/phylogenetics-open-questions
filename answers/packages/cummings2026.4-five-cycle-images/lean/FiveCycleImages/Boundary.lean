module

public import FiveCycleImages.Domain
public import FiveCycleImages.Physical

@[expose] public noncomputable section

namespace FiveCycleImages


private lemma forces_row (j : Row) (rev : Bool) (p : Params) (hx : 0 ≤ p.x)
    (h : fits j rev (render j rev p)) : rowDomain j p := by
  have hm := h
  unfold fits render at hm
  rw [orient_twice] at hm
  cases j with
  | B =>
    simp only [reduce_expand0] at hm
    exact domain_forced04 false _ hm.2
  | AB =>
    simp only [reduce_expand4] at hm
    exact domain_forced04 true _ hm.2
  | C =>
    simp only [reduce_expand1] at hm
    exact domain_forced1 _ hm.2
  | BC =>
    simp only [reduce_expand5] at hm
    exact domain_forced5 _ hx hm.2
  | CD =>
    simp only [reduce_expand6] at hm
    exact domain_forced6 _ hx hm.2

private lemma recover_nonnegative (j : Row) (v : Visible) (hz : 0 ≤ v.z)
    (h : rowDomain j (effective j v)) : physical j (effective j v) = v := by
  have ht : unit v.t := by cases j <;> exact ⟨h.1.2.2.1,h.1.2.2.2.1⟩
  have ht' := sub_ne_zero.mpr ht.2.ne'
  have hr : (v.z^6) ^ (6 : ℝ)⁻¹ = v.z := by
    simpa using Real.pow_rpow_inv_natCast hz (by decide : 6 ≠ (0 : ℕ))
  cases j with
  | B | AB =>
    simp [effective, physical, mul_div_cancel_left₀ _ ht', hr]
  | C =>
    simp [effective, physical, mul_div_cancel_left₀ _ ht', hr,
      mul_div_cancel_left₀ _ ht.1.ne']
  | BC =>
    have hx : 0 < v.x := h.2.1.1
    have h5 : v.t*v.z*v.x/(v.t*v.x) = v.z := by
      rw [div_eq_iff (mul_pos ht.1 hx).ne']
      ring
    simp [physical,effective,mul_div_cancel_left₀ _ ht',h5]
  | CD =>
    have hx : 0 < v.x := h.2.1.1
    simp [physical,effective,mul_div_cancel_left₀ _ ht',mul_div_cancel_left₀ _ hx.ne',
      mul_div_cancel_left₀ _ ht.1.ne']

/-- On nonnegative input, passing the strict image test forces interior visible parameters. -/
theorem strict_forced (j : Row) (rev : Bool) (v : Visible)
    (ht : 0 ≤ v.t) (hx : 0 ≤ v.x) (hz : 0 ≤ v.z) :
    fits j rev (render j rev (effective j v)) ↔ interior v := by
  refine ⟨?_, (visible_image j rev (render j rev (effective j v))).1 v⟩
  intro h
  have hx' : 0 ≤ (effective j v).x := by
    cases j <;> simp only [effective] <;> positivity
  have hp := forces_row _ _ _ hx' h
  have hi := (physical_effective _ _ hp).1
  rwa [recover_nonnegative j v hz hp] at hi

end FiveCycleImages
