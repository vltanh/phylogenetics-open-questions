module
public import SokalDrop.Selection
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop
open Set Polynomial

private theorem poly_eval (f : Form) (z : ℝ) : (poly f).eval z = quadratic f z := by
  simp [poly, quadratic]
private theorem degree_two (f : Form) : (poly f).natDegree ≤ 2 := by
  unfold poly
  compute_degree

theorem break_count (rules : List Constraint) : (breaks rules).card ≤ 2*rules.length := by
  classical
  unfold breaks
  apply le_trans (List.toFinset_card_le _)
  induction rules with
  | nil => simp
  | cons r rs ih =>
    have h := ((poly r.form).roots.toFinset_card_le.trans (poly r.form).card_roots').trans (degree_two _)
    simp only [List.flatMap_cons, List.length_append, Finset.length_toList, List.length_cons]
    omega

private theorem same_sign (rules : List Constraint) {r : Constraint} (hr : r ∈ rules)
    {x y : ℝ} (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, z ∉ breaks rules) :
    accepts r.strict (quadratic r.form x) ↔ accepts r.strict (quadratic r.form y) := by
  classical
  by_cases hp : poly r.form = 0
  · simp [← poly_eval, hp]
  have hn (z : ℝ) (hz : z ∈ Icc x y) : quadratic r.form z ≠ 0 := by
    intro he
    have root := (Polynomial.mem_roots hp).2 (show (poly r.form).eval z = 0 by rwa [poly_eval])
    apply h z hz
    simp only [breaks, List.mem_toFinset, List.mem_flatMap, Finset.mem_toList, Multiset.mem_toFinset]
    exact ⟨r,hr,root⟩
  have hc : Continuous (quadratic r.form) := by unfold quadratic; fun_prop
  have hx := hn x ⟨le_rfl,hxy⟩
  have hy := hn y ⟨hxy,le_rfl⟩
  have pos : 0 < quadratic r.form x ↔ 0 < quadratic r.form y := by
    constructor
    · intro hpos
      by_contra! hneg
      obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hxy hc.continuousOn (show (0:ℝ) ∈
        Icc (quadratic r.form y) (quadratic r.form x) from ⟨hneg,hpos.le⟩)
      exact hn z hz he
    · intro hpos
      by_contra! hneg
      obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy hc.continuousOn (show (0:ℝ) ∈
        Icc (quadratic r.form x) (quadratic r.form y) from ⟨hneg,hpos.le⟩)
      exact hn z hz he
  cases r.strict
  · change 0 ≤ _ ↔ 0 ≤ _
    constructor
    · intro h
      exact (pos.mp (lt_of_le_of_ne h (Ne.symm hx))).le
    · intro h
      exact (pos.mpr (lt_of_le_of_ne h (Ne.symm hy))).le
  · exact pos

theorem constant_on_gaps (rules : List Constraint) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, z ∉ breaks rules) :
    halfAngle x ∈ region rules ↔ halfAngle y ∈ region rules := by
  rw [polynomial_region _ hx, polynomial_region _ (hx.trans hxy)]
  exact forall_congr' fun r => forall_congr' fun hr => same_sign rules hr hxy h

end SokalDrop
