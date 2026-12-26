module

public import TwoCycleChains.MimicWindow
public import TwoCycleChains.Ordinary

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

theorem second_coordinates (s : ℝ) (hs : s ∈ window) :
    ∃ x y, interior x ∧ interior y ∧ signature (.cycle (1/2) x y) =
      ![secondA s,secondB s,secondD s,secondShift s] := by
  obtain ⟨hx,hx',hy,hy',ha,hb⟩ := half_image_inverse (window_image s hs)
  set x := halfX (secondA s) (secondB s)
  set y := halfY (secondA s) (secondB s)
  have hpos := window_pos s hs
  have hsum : x+y = s := by
    unfold survive2 secondA at ha
    linarith
  have hcube : x^3+y^3 = cubeSum s := by
    unfold survive3 at hb
    unfold cubeSum
    linarith
  have hprod : x*y = xyProduct s := by
    unfold xyProduct
    rw [← hcube]
    apply (eq_div_iff (by positivity : 3*s ≠ 0)).mpr
    rw [← hsum]
    ring
  refine ⟨x,y,⟨hx,hx'⟩,⟨hy,hy'⟩,?_⟩
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · change survive4 _ _ _ = secondD s
    rw [secondD,← hcube,← hprod]
    unfold survive4
    ring
  change offset4 _ _ _ = secondShift s
  calc
    _ = (2 - 3*(x+y) + 6*(x*y) - (x^3+y^3))/24 := by unfold offset4; ring
    _ = _ := by
      rw [hsum,hprod,hcube]
      unfold secondShift xyProduct cubeSum secondB
      field_simp
      ring

private lemma spacer_choice (s : ℝ) (hs : s ∈ window) :
    ∃ z, interior z ∧ 1/12000 + 5877441/8000000*z^6*secondShift s = 0 := by
  let k := -(5877441/8000000)*secondShift s
  have h : 1/12000 < k := window_shift s hs
  have hk : 0 < k := by linarith
  have h0 : 0 < (1/12000)/k := by positivity
  have h1 : (1/12000)/k < 1 := (div_lt_one hk).mpr h
  let z := ((1/12000)/k)^((6:ℝ)⁻¹)
  have hz : z^6 = (1/12000)/k := by
    simpa [z] using Real.rpow_inv_natCast_pow h0.le (by decide : 6 ≠ 0)
  refine ⟨z,⟨Real.rpow_pos_of_pos h0 _,Real.rpow_lt_one h0.le h1 (by positivity)⟩,?_⟩
  have he := (eq_div_iff hk.ne').mp hz
  unfold k at he
  linarith

theorem fixed_coordinates :
    signature fixedCycle = ![19/20,3429/4000,5877441/8000000,1/12000] := by
  funext i
  fin_cases i <;> norm_num [fixedCycle,signature,survive2,survive3,survive4,offset4]

theorem universal_mimic :
    ∃ x y z w, interior x ∧ interior y ∧ interior z ∧ interior w ∧
      Equivalent [fixedCycle,.edge z,.cycle (1/2) x y] [.edge w] := by
  obtain ⟨s,hs,he⟩ := window_root
  obtain ⟨x,y,hx,hy,heq⟩ := second_coordinates s hs
  obtain ⟨z,hz,hoff⟩ := spacer_choice s hs
  have hA : interior (secondA s) := by
    obtain ⟨hl,hu⟩ := hs
    unfold secondA
    exact ⟨by linarith,by linarith⟩
  refine ⟨x,y,z,19/20*z*secondA s,hx,hy,hz,?_,?_⟩
  · have hz0 := hz.1
    have hh : 19/20*z < 1 := by linarith [hz.2]
    exact ⟨mul_pos (by positivity) hA.1,(mul_lt_of_lt_one_left hA.1 hh).trans hA.2⟩
  have hB : 3429/4000*secondB s = (19/20*secondA s)^3 := by
    unfold secondB secondA
    ring
  unfold mismatch at he
  rw [replace_by_edge]
  simp only [summary,fixed_coordinates,heq,combine]
  norm_num [signature]
  refine ⟨by ring,?_,?_,?_⟩
  · linear_combination z^3*hB
  · linear_combination z^6*he
  linarith

end TwoCycleChains
