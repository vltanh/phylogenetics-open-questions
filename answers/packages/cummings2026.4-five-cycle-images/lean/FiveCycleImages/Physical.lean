module

public import FiveCycleImages.PhysicalDefs
public import FiveCycleImages.Full

@[expose] public noncomputable section

namespace FiveCycleImages


private lemma sixth_power {z : ℝ} (hz : unit z) : unit (z^6) :=
  ⟨pow_pos hz.1 _, pow_lt_one₀ hz.1.le hz.2 (by decide)⟩

private lemma sixth_root {z : ℝ} (hz : unit z) : unit (z ^ (6 : ℝ)⁻¹) :=
  ⟨Real.rpow_pos_of_pos hz.1 _, Real.rpow_lt_one hz.1.le hz.2 (by norm_num)⟩

private lemma root_pow {z : ℝ} (hz : unit z) : (z ^ (6 : ℝ)⁻¹)^6 = z := by
  simpa using Real.rpow_inv_natCast_pow hz.1.le (by decide : 6 ≠ (0 : ℕ))

private lemma pow_root {z : ℝ} (hz : unit z) : (z ^ 6) ^ (6 : ℝ)⁻¹ = z := by
  simpa using Real.pow_rpow_inv_natCast hz.1.le (by decide : 6 ≠ (0 : ℕ))

private lemma common_of_interior {b t l : ℝ} (hb : unit b) (ht : unit t) (hl : unit l) :
    common b t ((1-t)*l) :=
  ⟨hb.1, hb.2, ht.1, ht.2, mul_pos (sub_pos.mpr ht.2) hl.1,
    mul_lt_of_lt_one_right (sub_pos.mpr ht.2) hl.2⟩

private lemma ordered_ratio {x t : ℝ} (hx : 0 < x) (hlt : x < t) : unit (x/t) :=
  ⟨div_pos hx (hx.trans hlt), (div_lt_one (hx.trans hlt)).mpr hlt⟩

/-- The direct physical tuple gives admissible effective parameters and is recovered. -/
theorem effective_physical (j : Row) (v : Visible) (hv : interior v) :
    rowDomain j (effective j v) ∧ physical j (effective j v) = v := by
  obtain ⟨hd, ht, hl, hx, hz⟩ := hv
  have hc := common_of_interior hd ht hl
  have hv' := sub_ne_zero.mpr ht.2.ne'
  constructor
  · cases j with
    | B | AB => exact ⟨hc, hx, sixth_power hz⟩
    | C =>
      exact ⟨hc, mul_pos ht.1 hx.1, mul_lt_of_lt_one_right ht.1 hx.2, sixth_power hz⟩
    | BC =>
      have hh : v.t*v.z*v.x < v.t*v.x :=
        mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right ht.1 hz.2) hx.1
      have hp := mul_pos (mul_pos ht.1 hz.1) hx.1
      refine ⟨hc, hx, hp, ?_⟩
      change (v.t*v.z*v.x)^2 < v.t^2*v.x^2
      rw [← mul_pow]
      exact (sq_lt_sq₀ hp.le (mul_pos ht.1 hx.1).le).mpr hh
    | CD =>
      have hh := mul_lt_of_lt_one_right hx.1 hd.2
      have hp := mul_pos hx.1 hd.1
      exact ⟨common_of_interior ⟨hp,hh.trans hx.2⟩ ht hl, hx,
        (sq_lt_sq₀ hp.le hx.1.le).mpr hh, mul_pos ht.1 hz.1,
        mul_lt_of_lt_one_right ht.1 hz.2⟩
  have h5 : v.t*v.z*v.x/(v.t*v.x) = v.z := by
    rw [div_eq_iff (mul_pos ht.1 hx.1).ne']
    ring
  cases j <;> simp [physical, effective, mul_div_cancel_left₀ _ hv',
    mul_div_cancel_left₀ _ ht.1.ne', mul_div_cancel_left₀ _ hx.1.ne', pow_root hz, h5]

/-- Every allowed effective tuple comes from an interior physical tuple. -/
theorem physical_effective (j : Row) (p : Params) (hp : rowDomain j p) :
    interior (physical j p) ∧ effective j (physical j p) = p := by
  have hc : common p.b p.t p.y := by cases j <;> exact hp.1
  obtain ⟨hb, hb', ht, ht', hy, hy'⟩ := hc
  have hd : unit p.b := ⟨hb,hb'⟩
  have ht0 : unit p.t := ⟨ht,ht'⟩
  have hl := ordered_ratio hy hy'
  have hyl := mul_div_cancel₀ p.y (sub_ne_zero.mpr ht'.ne')
  cases j with
  | B | AB =>
      obtain ⟨_,hx,hz⟩ := show domain04 p from hp
      refine ⟨⟨hd,ht0,hl,hx,sixth_root hz⟩, ?_⟩
      simp [physical,effective,hyl,root_pow hz]
  | C =>
    obtain ⟨_,hx,hx',hz⟩ := show domain1 p from hp
    refine ⟨⟨hd,ht0,hl,ordered_ratio hx hx',sixth_root hz⟩, ?_⟩
    simp [physical,effective,hyl,root_pow hz,mul_div_cancel₀ _ ht.ne']
  | BC =>
    obtain ⟨_,hx,hz,hsq⟩ := show domain5 p from hp
    have hh : p.z < p.t*p.x := by
      apply (sq_lt_sq₀ hz.le (mul_pos ht hx.1).le).mp
      rw [mul_pow]
      exact hsq
    refine ⟨⟨hd,ht0,hl,hx,ordered_ratio hz hh⟩, ?_⟩
    have h5 : p.t*(p.z/(p.t*p.x))*p.x = p.z := by
      rw [mul_right_comm, mul_div_cancel₀ _ (mul_pos ht hx.1).ne']
    simp [physical,effective,hyl,h5]
  | CD =>
    obtain ⟨_,hx,hsq,hz,hz'⟩ := show domain6 p from hp
    have hh := (sq_lt_sq₀ hb.le hx.1.le).mp hsq
    refine ⟨⟨ordered_ratio hb hh,ht0,hl,hx,ordered_ratio hz hz'⟩, ?_⟩
    simp [physical,effective,hyl,mul_div_cancel₀ _ hx.1.ne',mul_div_cancel₀ _ ht.ne']

/-- Exact image and unique recovery in the physical open cube. -/
theorem visible_image (j : Row) (rev : Bool) (u : CF) :
    (∀ v, interior v → fits j rev (render j rev (effective j v))) ∧
    (fits j rev u ↔ ∃! v, interior v ∧ render j rev (effective j v) = u) := by
  obtain ⟨hf,hi⟩ := full_image j rev u
  have h (v : Visible) (hv : interior v) := hf _ (effective_physical j v hv).1
  refine ⟨h, ?_⟩
  constructor
  · intro hu
    obtain ⟨p, ⟨hp,he⟩, huniq⟩ := hi.mp hu
    obtain ⟨hv,hr⟩ := physical_effective j p hp
    refine ⟨physical j p, ⟨hv,by rw [hr,he]⟩, ?_⟩
    rintro v ⟨hv',he'⟩
    obtain ⟨hp',hr'⟩ := effective_physical j v hv'
    rw [← huniq _ ⟨hp',he'⟩,hr']
  rintro ⟨v, ⟨hv,rfl⟩, _⟩
  exact h v hv

end FiveCycleImages
