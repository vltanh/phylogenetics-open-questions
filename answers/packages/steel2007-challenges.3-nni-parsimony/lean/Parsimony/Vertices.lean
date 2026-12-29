module
public import Parsimony.Triangle
@[expose] public noncomputable section
namespace Parsimony

variable {y : ℝ}


set_option maxHeartbeats 1400000 in
theorem corner_BB (hy : 0 < y) :
    feasible y (base y) (fixed y) (base y) (fixed y) := by
  have es : getS (base y) (fixed y) (base y) (fixed y) - base y =
      0 := by
    unfold getS fixed base low
    field_simp
    ring
  have ed : spare y (base y) (fixed y) (base y) (fixed y) =
      0 := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  constructor <;> exact le_rfl

set_option maxHeartbeats 1400000 in
theorem corner_BQ (hy : 0 < y) :
    feasible y (base y) (fixed y) (base y) (base y*corr y) := by
  have es : getS (base y) (fixed y) (base y) (base y*corr y) - base y =
      y*(y + 1)^2*(5*y + 3)/((y^2 + 4*y + 2)*(2*y^2 + 6*y + 3)^2) := by
    unfold getS fixed base low corr
    field_simp
    ring
  have ed : spare y (base y) (fixed y) (base y) (base y*corr y) =
      (y + 1)*(5*y + 3)*(2*y^4 + 24*y^3 + 42*y^2 + 27*y + 6)/(2*(2*y + 1)*(y^2 + 4*y + 2)^2*(2*y^2 + 6*y + 3)^2) := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 1400000 in
theorem corner_BT (hy : 0 < y) :
    feasible y (base y) (fixed y) 1 (corr y) := by
  have es : getS (base y) (fixed y) 1 (corr y) - base y =
      y*(5*y + 3)/(2*(y^2 + 4*y + 2)*(2*y^2 + 6*y + 3)) := by
    unfold getS fixed base low corr
    field_simp
    ring
  have ed : spare y (base y) (fixed y) 1 (corr y) =
      (16*y^5 + 82*y^4 + 184*y^3 + 196*y^2 + 97*y + 18)/(4*(2*y + 1)*(y^2 + 4*y + 2)^2*(2*y^2 + 6*y + 3)) := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 1400000 in
theorem corner_QQ (hy : 0 < y) :
    feasible y (base y) (base y*corr y) (base y) (base y*corr y) := by
  have es : getS (base y) (base y*corr y) (base y) (base y*corr y) - base y =
      (y + 1)^2*(y + 3)*(2*y + 1)^2*(5*y + 3)/(2*(y^2 + 4*y + 2)^2*(2*y^2 + 6*y + 3)^2) := by
    unfold getS base corr
    field_simp
    ring
  have ed : spare y (base y) (base y*corr y) (base y) (base y*corr y) =
      (y + 1)*(5*y + 3)*(4*y^5 + 52*y^4 + 182*y^3 + 223*y^2 + 114*y + 21)/(4*(y^2 + 4*y + 2)^3*(2*y^2 + 6*y + 3)^2) := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 1400000 in
theorem corner_QT (hy : 0 < y) :
    feasible y (base y) (base y*corr y) 1 (corr y) := by
  have es : getS (base y) (base y*corr y) 1 (corr y) - base y =
      (y + 3)*(2*y + 1)^2*(5*y + 3)/(4*(y^2 + 4*y + 2)^2*(2*y^2 + 6*y + 3)) := by
    unfold getS base corr
    field_simp
    ring
  have ed : spare y (base y) (base y*corr y) 1 (corr y) =
      (16*y^6 + 108*y^5 + 292*y^4 + 442*y^3 + 373*y^2 + 160*y + 27)/(8*(y^2 + 4*y + 2)^3*(2*y^2 + 6*y + 3)) := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 1400000 in
theorem corner_TT (hy : 0 < y) :
    feasible y 1 (corr y) 1 (corr y) ∧ 0 < getS 1 (corr y) 1 (corr y) - base y := by
  have es : getS 1 (corr y) 1 (corr y) - base y =
      (2*y + 1)^2*(6*y^2 + 22*y + 11)/(8*(y^2 + 4*y + 2)^2*(2*y^2 + 6*y + 3)) := by
    unfold getS base corr
    field_simp
    ring
  have ed : spare y 1 (corr y) 1 (corr y) =
      (32*y^4 + 172*y^3 + 280*y^2 + 178*y + 39)/(16*(y^2 + 4*y + 2)^3) := by
    unfold spare getD getS slope fixed base low corr
    field_simp
    ring
  unfold feasible
  rw [es,ed]
  exact ⟨⟨by positivity, by positivity⟩, by positivity⟩

end Parsimony
