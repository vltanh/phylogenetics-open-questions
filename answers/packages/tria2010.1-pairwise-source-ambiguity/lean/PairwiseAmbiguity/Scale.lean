module

public import PairwiseAmbiguity.Residual

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

/-- `lem:residual` The permitted weight is below both internal fidelity and one. -/
theorem small_weight (a : Fin 4 → ℝ) (b w : ℝ) (ha : Positive a b)
    (hw : w < slack (fidelity .ab_cd a b)/8) : w < b ∧ w < 1 := by
  have p := (slack_bounds (fidelity .ab_cd a b)).1 1
  rw [pair1] at p
  have u := (mul_lt_of_lt_one_right (ha.1 0).1 (ha.1 2).2).trans (ha.1 0).2
  have h := mul_lt_mul_of_pos_right u ha.2.1
  constructor <;> linarith [ha.2.1,ha.2.2]

/-- `lem:scale` The rational scale solves the prescribed center with nonzero denominator. -/
theorem scale_formula (a : Fin 4 → ℝ) (b w : ℝ) (ha : Positive a b)
    (hw : 0 < w) (hw' : w < b) :
    0 < denominator a w (fidelity .ab_cd a b) ∧
    rootScale a w (fidelity .ab_cd a b) = 8*b / (56*b - 3*w) ∧
    0 < rootScale a w (fidelity .ab_cd a b) ∧ rootScale a w (fidelity .ab_cd a b) < 1 := by
  have hp := ha.2.1
  have hd : 0 < 56*b - 3*w := by linarith
  have hP : 0 < fourth a := prod_pos fun i _ => (ha.1 i).1
  have hnum : numerator a w (fidelity .ab_cd a b) = fourth a * w * b / 16 := by
    simp [numerator,fourth,Fin.prod_univ_four]
    ring
  have hden : denominator a w (fidelity .ab_cd a b) = fourth a * w * (56*b - 3*w) / 128 := by
    simp [denominator,fourth,Fin.prod_univ_four]
    ring
  have eq : rootScale a w (fidelity .ab_cd a b) = 8*b / (56*b - 3*w) := by
    rw [rootScale,hnum,hden]
    field_simp
    ring
  rw [eq,hden]
  exact ⟨by positivity,rfl,by positivity,(div_lt_one hd).mpr (by linarith)⟩

/-- `lem:scale` The alternative has positive edge parameters. -/
theorem competitor_positive (a : Fin 4 → ℝ) (b z : ℝ) (ha : Positive a b) (hz : 0 < z ∧ z < 1) :
    Positive (alternatives a z) (1/2) := by
  refine ⟨fun i => ?_,by norm_num⟩
  have hh (i) := ha.1 i
  fin_cases i
  · change 0 < a 0/2 ∧ a 0/2 < 1
    constructor <;> linarith [hh 0]
  · exact ⟨mul_pos (hh 1).1 hz.1, (mul_lt_of_lt_one_right (hh 1).1 hz.2).trans (hh 1).2⟩
  · change 0 < a 2/8 ∧ a 2/8 < 1
    constructor <;> linarith [hh 2]
  · change 0 < a 3/2 ∧ a 3/2 < 1
    constructor <;> linarith [hh 3]

private theorem det_equation (a : Fin 4 → ℝ) (v : PairVector) (z w : ℝ) :
    let u := competitor a z
    (v 1 - w*u 1)*(v 4 - w*u 4) - (v 2 - w*u 2)*(v 3 - w*u 3) =
      numerator a w v - z * denominator a w v := by
  norm_num [competitor,alternatives,fidelity,leftTaxon,rightTaxon,leftSide,numerator,denominator]
  ring

/-- `lem:scale` The affine determinant equation gives the exact residual pair match. -/
theorem solve_residue (a : Fin 4 → ℝ) (v : PairVector) (w : ℝ)
    (hw : w < 1) (hd : denominator a w v ≠ 0)
    (hs : 0 < slack (residue v (competitor a (rootScale a w v)) w)) :
    Image .ab_cd (residue v (competitor a (rootScale a w v)) w) ∧
    mix w (residue v (competitor a (rootScale a w v)) w) (competitor a (rootScale a w v)) = v := by
  let z := rootScale a w v
  let u := competitor a z
  have he : (v 1-w*u 1)*(v 4-w*u 4) = (v 2-w*u 2)*(v 3-w*u 3) := by
    apply sub_eq_zero.mp
    rw [show (v 1-w*u 1)*(v 4-w*u 4) - (v 2-w*u 2)*(v 3-w*u 3) = _
      from det_equation a v z w,show z = rootScale a w v from rfl,rootScale,div_mul_cancel₀ _ hd,sub_self]
  refine ⟨(quartet_pair_image _).mpr ⟨hs,?_⟩,?_⟩
  · simp only [residue,div_mul_div_comm]
    rw [he]
  · funext i
    simp only [mix,residue,mul_div_cancel₀ _ (sub_pos.mpr hw).ne',sub_add_cancel]

end PairwiseAmbiguity
