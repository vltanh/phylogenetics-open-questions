import PolytopeCalibration.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace PolytopeCalibration

private noncomputable def scale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k

private noncomputable def choiceWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

private theorem choice_sum (p : ℝ) : ∑ b : Bool, choiceWeight p b = 1 := by
  simp [choiceWeight]

/-- Under uniform emissions the raw-string likelihood does not depend on the block probability. -/
theorem regenerativeLaw (k : ℕ) (p : ℝ) (_hp : 0 < p ∧ p < 1) :
    (∑ h : Fin k → Bool, regenerativeWeight p h) =
      (1 / 2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k := by
  change (∑ h : Fin k → Bool, scale k * ∏ j, choiceWeight p (h j)) = scale k
  rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => choiceWeight p b)]
  simp only [choice_sum, prod_const_one, mul_one]

private theorem strictly_lower_path {k : ℕ} (p : ℝ) (winner : Bool) (h : Fin k → Bool)
    (other : h ≠ fun _ => winner) (hp : 0 < p) (hp' : p < 1)
    (order : choiceWeight p (!winner) < choiceWeight p winner) :
    regenerativeWeight p h < regenerativeWeight (k := k) p (fun _ => winner) := by
  classical
  have choice_pos (b : Bool) : 0 < choiceWeight p b := by cases b <;> simp [choiceWeight,hp,hp']
  have choice_le (b : Bool) : choiceWeight p b ≤ choiceWeight p winner := by
    by_cases same : b = winner
    · simp [same]
    · have eq : b = !winner := by cases b <;> cases winner <;> simp_all
      rw [eq]
      exact order.le
  have witness : ∃ j, h j ≠ winner := by
    by_contra! no
    exact other (funext no)
  obtain ⟨j, diff⟩ := witness
  have strict : choiceWeight p (h j) < choiceWeight p winner := by
    have eq : h j = !winner := by cases atj : h j <;> cases winner <;> simp_all
    rwa [eq]
  change scale k * (∏ i, choiceWeight p (h i)) < scale k * ∏ i : Fin k, choiceWeight p winner
  apply mul_lt_mul_of_pos_left _ (scale_pos k)
  exact prod_lt_prod₀ (fun i _ => choice_pos (h i)) (fun i _ => choice_le (h i)) ⟨j, mem_univ _, strict⟩

private theorem regenerative_event {k : ℕ} (p : ℝ) (j : Fin k) :
    mass (regenerativeWeight p) (fun h => h j = true) = scale k * p := by
  classical
  let f := fun i : Fin k => fun b : Bool => if i = j ∧ b = false then 0 else choiceWeight p b
  have factor (h : Fin k → Bool) : (if h j = true then regenerativeWeight p h else 0) =
      scale k * ∏ i, f i (h i) := by
    by_cases pos : h j = true
    · rw [ite_eq_left pos]
      unfold regenerativeWeight scale
      congr 1
      refine prod_congr rfl fun i _ => ?_
      by_cases eq : i = j
      · subst i; simp [f,choiceWeight,pos]
      · simp [f,choiceWeight,eq]
    · rw [ite_eq_right pos]
      have falseAt : h j = false := by cases hj : h j <;> simp_all
      rw [prod_eq_zero (mem_univ j) (by simp [f,falseAt]), mul_zero]
  have total : mass (regenerativeWeight p) (fun h => h j = true) =
      ∑ h : Fin k → Bool, scale k * ∏ i, f i (h i) := by
    unfold mass
    refine sum_congr rfl fun h _ => ?_
    by_cases hb : h j = true <;> simpa [hb] using factor h
  rw [total, ← mul_sum, ← Fintype.prod_sum f]
  congr 1
  rw [prod_eq_single j]
  · simp [f,choiceWeight]
  · intro i _ ne
    simp only [f,ne,false_and,ite_false,choice_sum]
  · simp

/-- The two extreme parameters have opposite unique paths, with posterior match probability p. -/
theorem regenerativeDecoders (k : ℕ) (_hk : 0 < k) :
    (∀ h : Fin k → Bool, h ≠ (fun _ => false) →
       regenerativeWeight (1 / 8) h < regenerativeWeight (k := k) (1 / 8) (fun _ => false)) ∧
    (∀ h : Fin k → Bool, h ≠ (fun _ => true) →
       regenerativeWeight (7 / 8) h < regenerativeWeight (k := k) (7 / 8) (fun _ => true)) ∧
    ∀ j : Fin k, ∀ p : ℝ, 0 < p → p < 1 →
      mass (regenerativeWeight p) (fun h => h j = true) /
        (∑ h : Fin k → Bool, regenerativeWeight p h) = p := by
  refine ⟨?_, ?_, ?_⟩
  · intro h notwinner
    exact strictly_lower_path _ false h notwinner (by norm_num) (by norm_num) (by norm_num [choiceWeight])
  · intro h notwinner
    exact strictly_lower_path _ true h notwinner (by norm_num) (by norm_num) (by norm_num [choiceWeight])
  · intro j p hp h1
    rw [regenerative_event p j, regenerativeLaw k p ⟨hp,h1⟩]
    change scale k * p / scale k = p
    exact mul_div_cancel_left₀ _ (scale_pos k).ne'

end PolytopeCalibration
