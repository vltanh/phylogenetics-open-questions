module

public import ExactCycleTest.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem three_cycle_image (i : Axis) (p : CF) :
    (∃ t : TriangleParameters, threeCycle i t = p) ↔
      ∃ x : ℝ, 1 / 6 < x ∧ x < 1 ∧ branch i x = p := by
  constructor
  · rintro ⟨t, rfl⟩
    let g := t.gamma
    have hg : 0 < g := t.gamma_pos
    have hg' : 0 < 1 - g := sub_pos.mpr t.gamma_lt_one
    let A := (1-g)^2 * t.x 1 + g*(1-g)*(3-t.x 2) + g^2 * t.x 3
    have h₁ := t.x_pos 1
    have h₂ : 0 < 3 - t.x 2 := by linarith [t.x_lt_one 2]
    have h₃ := t.x_pos 3
    have hA : 0 < A := by unfold A; positivity
    have hB : A < 5/4 := by
      unfold A
      nlinarith [mul_lt_mul_of_pos_left (t.x_lt_one 1) (sq_pos_of_pos hg'),
        mul_lt_mul_of_pos_left (show 3-t.x 2 < 3 by linarith [t.x_pos 2]) (mul_pos hg hg'),
        mul_lt_mul_of_pos_left (t.x_lt_one 3) (sq_pos_of_pos hg), sq_nonneg (g-1/2)]
    refine ⟨1 - 2/3 * t.x 0 * A, ?_, ?_, rfl⟩
    · nlinarith [mul_lt_mul_of_pos_right (t.x_lt_one 0) hA]
    · nlinarith [mul_pos (t.x_pos 0) hA]
  · rintro ⟨x, hx, hx', rfl⟩
    let d := x - 1/6
    let A := 5/4 - 3*d/4
    let h := 3*(1-x)/2
    have hd : 0 < d := by unfold d; linarith
    have hd' : d < 1 := by unfold d; linarith
    have hh : 0 < h := by unfold h; linarith
    have hA : h < A := by unfold h A d; linarith
    have hA' := hh.trans hA
    have hp : 0 < h/A := div_pos hh hA'
    have hp' : h/A < 1 := (div_lt_one hA').2 hA
    let v : Fin 4 → ℝ := ![h/A, 1-d, d, 1-d]
    have hv : ∀ j, 0 < v j := by
      intro j; fin_cases j <;> simp [v] <;> linarith
    have hv' : ∀ j, v j < 1 := by
      intro j; fin_cases j <;> simp [v] <;> linarith
    refine ⟨⟨1/2, v, by norm_num, by norm_num, hv, hv'⟩, ?_⟩
    simp only [threeCycle]
    congr 1
    change 1 - 2/3 * (h/A) *
      ((1-1/2)^2 * (1-d) + 1/2*(1-1/2)*(3-d) + (1/2)^2 * (1-d)) = x
    rw [show (1-1/2:ℝ)^2 * (1-d) + 1/2*(1-1/2)*(3-d) + (1/2)^2 * (1-d) = A by
      unfold A; ring, mul_assoc, div_mul_cancel₀ h hA'.ne']
    unfold h
    ring

theorem four_cycle_inverse (p : CF) (hp : simplex p)
    (hpos : 0 < p 2) (h02 : p 2 < p 0) (h12 : p 2 < p 1) :
    let gamma := (1 + p 1 - p 0) / 2
    let u := 3 * p 2 / (1 + p 0 - p 1)
    let v := 3 * p 2 / (1 + p 1 - p 0)
    0 < gamma ∧ gamma < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ fourCycle gamma u v = p := by
  have hsum := hp.2
  rw [Fin.sum_univ_three] at hsum
  have h₀ : 3*p 2 < 1 + p 0 - p 1 := by linarith
  have h₁ : 3*p 2 < 1 + p 1 - p 0 := by linarith
  have d₀ : 0 < 1 + p 0 - p 1 := by linarith
  have d₁ : 0 < 1 + p 1 - p 0 := by linarith
  dsimp
  refine ⟨by linarith, by linarith, by positivity, (div_lt_one d₀).2 h₀,
    by positivity, (div_lt_one d₁).2 h₁, ?_⟩
  let g := (1 + p 1 - p 0)/2
  let u := 3*p 2/(1 + p 0 - p 1)
  let v := 3*p 2/(1 + p 1 - p 0)
  have cu : (1-g)*u = 3*p 2/2 := by
    rw [show 1-g = (1+p 0-p 1)/2 by unfold g; ring]
    unfold u
    field_simp
  have cv : g*v = 3*p 2/2 := by unfold g v; field_simp
  change fourCycle g u v = p
  have cg : g = (1 + p 1 - p 0) / 2 := rfl
  funext i
  fin_cases i <;> norm_num [fourCycle] <;> linarith

theorem anomalous_overlap (x : ℝ) (hx : 1/6 < x) (hlt : x < 1/3) :
    (∃ t : TriangleParameters, threeCycle 2 t = branch 2 x) ∧ fourImage (branch 2 x) := by
  have hs : simplex (branch 2 x) := by
    constructor
    · intro i; unfold branch; split <;> linarith
    · rw [Fin.sum_univ_three]; norm_num [branch]
  have hi := four_cycle_inverse (branch 2 x) hs (by simp [branch]; linarith)
    (by norm_num [branch]; linarith) (by norm_num [branch]; linarith)
  exact ⟨(three_cycle_image 2 _).2 ⟨x, hx, by linarith, rfl⟩,
    Equiv.refl _, _, _, _, hi⟩

theorem star_attained (i : Axis) :
    ∃ t : TriangleParameters, threeCycle i t = fun _ => 1/3 := by
  apply (three_cycle_image i _).2
  refine ⟨1/3, by norm_num, by norm_num, ?_⟩
  funext j
  unfold branch
  split <;> norm_num

theorem tree_overlap (i : Axis) (x : ℝ) (hx : 1/3 < x) (hlt : x < 1) :
    (∃ t : TriangleParameters, threeCycle i t = branch i x) ∧
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ 1 - 2/3*u = x := by
  exact ⟨(three_cycle_image _ _).2 ⟨x, by linarith, hlt, rfl⟩,
    3*(1-x)/2, by linarith, by linarith, by ring⟩

end ExactCycleTest
