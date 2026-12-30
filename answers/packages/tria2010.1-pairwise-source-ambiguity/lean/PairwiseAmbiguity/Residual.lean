module

public import PairwiseAmbiguity.QuartetDefs
public import PairwiseAmbiguity.Geometry

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

/-- `lem:residual` The minimum controls each coordinate and polynomial slack. -/
theorem slack_bounds (r : PairVector) :
    (∀ i, slack r ≤ r i) ∧ slack r ≤ r 3 - r 0*r 1 ∧ slack r ≤ r 1 - r 0*r 3 ∧
    slack r ≤ r 2 - r 5*r 1 ∧ slack r ≤ r 1 - r 5*r 2 ∧ slack r ≤ r 0*r 5 - r 1*r 4 := by
  have h : slack r ≤ slack r := le_rfl
  conv_rhs at h => unfold slack
  simp only [le_min_iff] at h
  obtain ⟨⟨⟨h0,h1⟩,h2,h3,h4,h5⟩,hs⟩ := h
  exact ⟨by intro i; fin_cases i <;> assumption,hs⟩

private theorem residual_bound (r u w e : ℝ) (hr : 0 < r ∧ r < 1) (hu : 0 < u ∧ u < 1)
    (hw : 0 < w) (hw' : w < 1/8) (he : 8*w < e) :
    |(r - w*u)/(1-w) - r| < e/7 := by
  have hl : 0 < 1-w := by linarith
  rw [div_sub' hl.ne', abs_div,abs_of_pos hl,div_lt_iff₀ hl,abs_lt]
  have hx : w < e/7 * (1-w) := by nlinarith
  constructor <;> nlinarith [mul_pos hw hr.1, mul_pos hw hu.1,
    mul_lt_of_lt_one_right hw hr.2, mul_lt_of_lt_one_right hw hu.2]

/-- `lem:residual` Subtracting a small component preserves strict positivity slacks. -/
theorem residual_positive (r u : PairVector) (w : ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (hu : ∀ i, 0 < u i ∧ u i < 1)
    (hw : 0 < w) (hbound : w < slack r / 8) :
    0 < slack (residue r u w) := by
  obtain ⟨h,h0,h1,h2,h3,h4⟩ := slack_bounds r
  have hs : 0 < slack r := by linarith
  have hs' : slack r < 1 := (h 0).trans_lt (hr 0).2
  let R := residue r u w
  let e := slack r / 7
  have he : 0 < e := by unfold e; positivity
  have hdiff (i) : |R i - r i| < e :=
    residual_bound _ _ _ _ (hr i) (hu i) hw (by linarith) (by linarith)
  have hR (i) : 0 < R i ∧ R i < 2 := by
    have := abs_lt.mp (hdiff i)
    unfold e at this
    constructor <;> linarith [h i,(hr i).2]
  have hd (i j) : |R i * R j - r i*r j| < 3*e := by
    rw [show R i * R j - r i*r j = R i*(R j - r j) + (R i - r i)*r j by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_pos (hR i).1,abs_of_pos (hr j).1]
    linarith [mul_lt_mul_of_pos_left (hdiff j) (hR i).1, mul_lt_mul_of_pos_right (hR i).2 he,
      mul_lt_mul_of_pos_right (hdiff i) (hr j).1, mul_lt_mul_of_pos_left (hr j).2 he]
  have aux (i j k : Fin 6) (hh : slack r ≤ r k - r i*r j) : R i*R j < R k := by
    have hde := abs_lt.mp (hd i j)
    have hke := abs_lt.mp (hdiff k)
    unfold e at *
    linarith
  refine (slack_pos _).mpr ⟨fun i => (hR i).1,aux _ _ _ h0,aux _ _ _ h1,
    aux _ _ _ h2,aux _ _ _ h3,?_⟩
  have hle := abs_lt.mp (hd 1 4)
  have hge := abs_lt.mp (hd 0 5)
  change R 1 * R 4 < R 0 * R 5
  unfold e at *
  linarith

end PairwiseAmbiguity
