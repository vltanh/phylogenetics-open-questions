module

public import DSelection.Process
public import DSelection.Main
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace DSelection

theorem diploid_frequency (x a h b : ℝ) :
    diploidMarginal (fun t : Bool => if t then x else 1-x)
      (fun i j => if i then (if j then b else h) else (if j then h else a)) true =
    selected a h b x := by
  simp only [diploidMarginal,selected,paired,avg,Fintype.sum_bool,meanFitness,
    Bool.false_eq_true, ↓reduceIte]
  congr 1 <;> ring

theorem scale_invariance (x a h b c : ℝ) (pos : 0 < c) :
    selected (c*a) (c*h) (c*b) x = selected a h b x := by
  rw [selected,selected,show meanFitness (c*a) (c*h) (c*b) x = c * meanFitness a h b x
    by unfold meanFitness; ring,show c*h*x*(1-x) + c*b*x^2 = c*(h*x*(1-x) + b*x^2) by ring,
    mul_div_mul_left _ _ pos.ne']

theorem ordered_pair_sign {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    abba a h b x z - baba a h b x z = z*(selected a h b x-x) ∧
    (0 < localD a h b x ↔ x < selected a h b x) := by
  have eq : abba a h b x z - baba a h b x z = z*(selected a h b x-x) := by
    unfold abba baba
    ring
  refine ⟨eq,?_⟩
  have ht : 0 < exposure a h b x z := by
    unfold exposure
    exact div_pos (by positivity) (meanFitness_pos ha hh hb hx hx1)
  have hi : 0 < abba a h b x z + baba a h b x z := by
    obtain ⟨A,B⟩ := pattern_factorization (z:=z) (meanFitness_pos ha hh hb hx hx1).ne'
    rw [A,B]
    exact add_pos (mul_pos ht (derived_pos hh hb hx hx1))
      (mul_pos ht (ancestral_pos ha hh hx hx1))
  rw [← local_contrast ha hh hb hx hx1 hz,contrast,lt_div_iff₀ hi,zero_mul,eq]
  exact ⟨fun h => sub_pos.mp (pos_of_mul_pos_right h hz.le),
    fun h => mul_pos hz (sub_pos.mpr h)⟩


theorem interval_witness {a h b d : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (between : (leftEnd a h < d ∧ d < rightEnd h b) ∨
      (rightEnd h b < d ∧ d < leftEnd a h)) :
    ∃ x, 0 < x ∧ x < 1 ∧ contrast (abba a h b x 1) (baba a h b x 1) = d := by
  let L := leftEnd a h
  let H := rightEnd h b
  let t := (d-L)/(H-L)
  change (L < d ∧ d < H) ∨ (H < d ∧ d < L) at between
  have bounds : 0 < t ∧ t < 1 := by
    unfold t
    rcases between with e|e
    · have pos := sub_pos.mpr (e.1.trans e.2)
      rw [div_lt_iff₀ pos]
      exact ⟨div_pos (sub_pos.mpr e.1) pos,by linarith⟩
    · have neg := sub_neg.mpr (e.1.trans e.2)
      rw [div_lt_iff_of_neg neg]
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr e.2) neg,by linarith⟩
  have eq : (1-t)*L + t*H = d := by
    have gap : H-L ≠ 0 := by rcases between with e | e <;> linarith
    unfold t
    field_simp
    ring
  obtain ⟨u,v,interp⟩ := interpolate_endpoints ha hh hb bounds.1 bounds.2
  obtain ⟨x0,x1,_⟩ := moments_realized u v
  refine ⟨_,x0,x1,?_⟩
  rw [local_contrast ha hh hb x0 x1 (by norm_num), ← moment_to_locus ha hh hb u v,interp]
  exact eq

theorem attainable_dose {d : ℝ} (lo : -1 < d) (hi : d < 1) :
    ∃ r, 0 < r ∧ contrast (tiltAbba r (1/2) 1) (tiltBaba r (1/2) 1) = d := by
  obtain ⟨hr,eq⟩ := every_interior_contrast lo hi
  have h := tilt_interior hr (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨_,hr,?_⟩
  rw [dose_contrast hr _ (tilt_pattern_ratio hr (by norm_num) (by norm_num))]
  · exact eq
  · unfold tiltBaba
    have := h.2
    positivity

theorem ordered_odds {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hi : x < 1) (hz : 0 < z) :
    tiltAbba r x z / (tiltAbba r x z + tiltBaba r x z) = r / (1+r) := by
  apply informative_probability hr _ (tilt_pattern_ratio hr hx hi)
  have := (tilt_interior hr hx hi).2
  unfold tiltBaba
  positivity

end DSelection
