module

public import PairwiseAmbiguity.Scale

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

/-- `lem:scale` The denominator, scale and residual satisfy the needed strict conditions. -/
theorem center_positive (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    let r := fidelity .ab_cd a b
    let z := rootScale a w r
    0 < denominator a w r ∧ (0 < z ∧ z < 1) ∧ 0 < slack (residue r (competitor a z) w) := by
  obtain ⟨hd,_,hz⟩ := scale_formula a b w ha hw (small_weight a b w ha hbound).1
  exact ⟨hd,hz,residual_positive _ _ _ (fidelity_range _ _ _ ha)
    (fidelity_range _ _ _ (competitor_positive a b _ ha hz)) hw hbound⟩

/-- `thm:match` Bound the quartet fourth coefficient from below. -/
theorem fourth_gap (a : Fin 4 → ℝ) (b w z : ℝ) (ha : Positive a b)
    (hw : 0 < w ∧ w < 1) (hz : 0 < z ∧ z < 1)
    (A : Fin 4 → ℝ) (c : ℝ)
    (he : fidelity .ab_cd A c = residue (fidelity .ab_cd a b) (competitor a z) w) :
    fourth a * (1+w/2) < (1-w)*fourth A + w*fourth (alternatives a z) := by
  have h0 := congrFun he 0
  have h5 := congrFun he 5
  rw [pair0] at h0
  rw [pair5] at h5
  have hp : 0 < fourth a := prod_pos fun i _ => (ha.1 i).1
  have hq : 0 < fourth (alternatives a z) :=
    prod_pos fun i _ => ((competitor_positive a b z ha hz).1 i).1
  have diff : 0 < 1-w := sub_pos.mpr hw.2
  have eq : (1-w)*fourth A = fourth a*((1-w*z/4)*(1-w/32))/(1-w) := by
    rw [fourth,Fin.prod_univ_four,mul_assoc (A 0 * A 1),h0,h5,fourth,Fin.prod_univ_four]
    norm_num [residue,competitor,alternatives,fidelity,leftTaxon,rightTaxon,leftSide]
    field_simp
    ring
  rw [eq]
  apply lt_add_of_lt_of_nonneg _ (mul_pos hw.1 hq).le
  rw [lt_div_iff₀ diff,mul_assoc]
  apply mul_lt_mul_of_pos_left _ hp
  nlinarith [mul_lt_of_lt_one_right hw.1 hz.2, mul_pos (sq_pos_of_pos hw.1) hz.1]

/-- `thm:match` Match all pairs while multiplying the fourth coefficient by more than one plus half the weight. -/
theorem quantitative_match (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      mix w (fidelity .ab_cd A c) (fidelity .ac_bd B d) = fidelity .ab_cd a b ∧
      fourth a * (1+w/2) < (1-w)*fourth A + w*fourth B := by
  let r := fidelity .ab_cd a b
  let z := rootScale a w r
  obtain ⟨hd,hz,hs⟩ := center_positive a b w ha hw hbound
  have hw' := (small_weight a b w ha hbound).2
  obtain ⟨⟨A,c,hA,he⟩,eq⟩ := solve_residue a r w hw' hd.ne' hs
  exact ⟨A,alternatives a z,c,1/2,hA,competitor_positive a b z ha hz,by rw [he]; exact eq,
    fourth_gap a b w z ha ⟨hw,hw'⟩ hz A c he⟩

/-- `thm:match` A prescribed alternative gives a strictly larger fourth coefficient. -/
theorem prescribed_alternative (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      mix w (fidelity .ab_cd A c) (fidelity .ac_bd B d) = fidelity .ab_cd a b ∧
      fourth a < (1-w)*fourth A + w*fourth B := by
  obtain ⟨A,B,c,d,hA,hB,eq,gap⟩ := quantitative_match a b w ha hw hbound
  have hp : 0 < fourth a := prod_pos fun i _ => (ha.1 i).1
  exact ⟨A,B,c,d,hA,hB,eq,lt_trans (lt_mul_of_one_lt_right hp (by linarith)) gap⟩

end PairwiseAmbiguity
