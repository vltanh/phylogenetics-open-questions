module

public import RateMoment.TripodDefs
public import RateMoment.Main

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem single_pattern (u r : ℝ) (x y z : Bool) :
    pattern u r x y z =
    (1 + (letter x + letter y + letter z) * Real.exp (-u*r) +
      letter x * letter y * Real.exp (-4*r) +
      (letter x + letter y) * letter z * Real.exp (-(2*u)*r) +
      letter x * letter y * letter z * Real.exp (-(u+4)*r)) / 8 := by
  have h1 : Real.exp (-u*r) = Real.exp (-(u-2)*r) * Real.exp (-2*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-4*r) = Real.exp (-2*r)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-(2*u)*r) = Real.exp (-u*r)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-(u+4)*r) = Real.exp (-u*r)*Real.exp (-4*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [pattern, Fintype.sum_bool, edge, h4, h3, h2, h1,
    show letter false = 1 from rfl, show letter true = -1 from rfl]
  ring

theorem tripod_formula (w r : ι → ℝ) (hw : ∑ i, w i = 1) (u : ℝ) (x y z : Bool) :
    tripod w r u x y z =
    (1 + (letter x + letter y + letter z) * laplace w r u +
      letter x * letter y * laplace w r 4 +
      (letter x + letter y) * letter z * laplace w r (2*u) +
      letter x * letter y * letter z * laplace w r (u+4)) / 8 := by
  simp only [tripod, average, single_pattern, laplace, mul_div_assoc', mul_add, mul_one,
    Finset.sum_add_distrib, hw, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  repeat' first | apply congrArg₂ (· + ·) | exact rfl |
    (apply Finset.sum_congr rfl; intro i _; ring)

theorem tripod_readouts (w r : ι → ℝ) (hw : ∑ i, w i = 1) (u : ℝ) :
    (∑ x, ∑ y, ∑ z, tripod w r u x y z * (letter x * letter y)) = laplace w r 4 ∧
    (∑ x, ∑ y, ∑ z, tripod w r u x y z * letter z) = laplace w r u ∧
    (∑ x, ∑ y, ∑ z, tripod w r u x y z * (letter x * letter z)) = laplace w r (2*u) ∧
    (∑ x, ∑ y, ∑ z, tripod w r u x y z * (letter x * letter y * letter z)) =
      laplace w r (u+4) := by
  simp only [Fintype.sum_bool, tripod_formula w r hw,
    show letter false = 1 from rfl, show letter true = -1 from rfl]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- `prop:readout` Finite tripod data are equivalent to the node values. -/
theorem tripod_iff (w r : ι → ℝ) (v s : κ → ℝ) (u t : ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1) :
    tripod w r u = tripod v s t ↔ sameNodes w r u v s t := by
  constructor
  · intro h
    have hw' := tripod_readouts w r hw u
    rw [h] at hw'
    have hv' := tripod_readouts v s hv t
    intro i
    fin_cases i
    · exact hw'.1.symm.trans hv'.1
    · exact hw'.2.1.symm.trans hv'.2.1
    · exact hw'.2.2.1.symm.trans hv'.2.2.1
    · exact hw'.2.2.2.symm.trans hv'.2.2.2
  · intro h
    have ha : laplace w r 4 = laplace v s 4 := h 0
    have hb : laplace w r u = laplace v s t := h 1
    have hc : laplace w r (2*u) = laplace v s (2*t) := h 2
    have hd : laplace w r (u+4) = laplace v s (t+4) := h 3
    funext x y z
    rw [tripod_formula w r hw, tripod_formula v s hv, ha,hb,hc,hd]

theorem laplace_strict (w r : ι → ℝ) (hw : supported w r) : StrictAnti (laplace w r) := by
  intro u t hut
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < w i := by
    by_contra! hh
    have hx : ∑ i, w i ≤ 0 := Finset.sum_nonpos hh
    rw [hw.2.1] at hx
    exact one_pos.not_ge hx
  have hterm (j : ι) (hj : 0 < w j) :
      w j * Real.exp (-t*r j) < w j * Real.exp (-u*r j) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (neg_lt_neg hut) (hw.2.2 j hj))) hj
  apply Finset.sum_lt_sum _ ⟨i, Finset.mem_univ _, hterm i hi⟩
  intro j _
  rcases (hw.1 j).eq_or_lt with hj | hj
  · simp [← hj]
  · exact (hterm j hj).le

/-- `prop:order` The sister-pair contrast orders the edge against the collision. -/
theorem clock_comparison (w r : ι → ℝ) (v s : κ → ℝ) (u t : ℝ)
    (hw : supported w r) (hv : supported v s)
    (h : tripod w r u = tripod v s t) :
    (u < 4 ↔ t < 4) ∧ (u = 4 ↔ t = 4) ∧ (4 < u ↔ 4 < t) := by
  have hh := (tripod_iff w r v s u t hw.2.1 hv.2.1).mp h
  have ha : laplace w r 4 = laplace v s 4 := hh 0
  have hb : laplace w r u = laplace v s t := hh 1
  have fw := laplace_strict w r hw
  have fv := laplace_strict v s hv
  exact ⟨by rw [← fw.lt_iff_gt, ha, hb, fv.lt_iff_gt],
    by rw [← fw.injective.eq_iff, ha, hb, fv.injective.eq_iff],
    by rw [← fw.lt_iff_gt, ha, hb, fv.lt_iff_gt]⟩

end RateMoment
