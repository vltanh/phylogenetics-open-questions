import TransversionCount.Defs

noncomputable section
open scoped BigOperators

namespace TransversionCount

theorem fromStates_toStates (x : Vec) : fromStates (toStates x) = x := by
  ext i
  fin_cases i <;> simp [fromStates, toStates] <;> ring

theorem toStates_fromStates (x : Vec) : toStates (fromStates x) = x := by
  ext i
  fin_cases i <;> simp [fromStates, toStates] <;> ring

theorem toStates_injective : Function.Injective toStates := by
  intro x y h
  have := congrArg fromStates h
  simpa only [fromStates_toStates] using this

theorem toStates_zero : toStates 0 = 0 := by
  ext i
  fin_cases i <;> simp [toStates]

theorem toStates_product (x y : Vec) (i : Letter) :
    toStates (multiply x y) i = toStates x i * toStates y i := by
  fin_cases i <;> simp [toStates, multiply, productVec] <;> ring

theorem sourceMatrix_action (p : Params) (x : Vec) (i : Letter) :
    (∑ j, sourceMatrix p i j * toStates x j) = toStates (operator p x) i := by
  fin_cases i <;>
    simp [sourceMatrix, operator, toStates, fromStates, unit, Fin.sum_univ_succ] <;> ring

theorem sourceMatrix_balanced (p : Params) : Balanced (sourceMatrix p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [sourceMatrix, operator, toStates, fromStates, unit, Fin.sum_univ_succ] <;> ring
  all_goals simp [sourceMatrix, operator, toStates, fromStates, unit] <;> ring

/-- The transformed family is exactly the literal source family, not a relaxation. -/
theorem balanced_sourceMatrix (M : Matrix4) (hM : Balanced M) :
    sourceMatrix (paramsOf M) = M := by
  rcases hM with ⟨hrow,h02,h12,h20,h30,hpur,hpyr⟩
  have h0 := hrow 0
  have h1 := hrow 1
  have h2 := hrow 2
  have h3 := hrow 3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceMatrix, paramsOf, operator, toStates, fromStates, unit] <;> linarith

theorem balanced_iff_parameters (M : Matrix4) :
    Balanced M ↔ ∃ p : Params, sourceMatrix p = M := by
  constructor
  · exact fun h => ⟨paramsOf M, balanced_sourceMatrix M h⟩
  · rintro ⟨p,rfl⟩
    exact sourceMatrix_balanced p

set_option maxHeartbeats 800000 in
/-- All seven interpolation matrices are strictly inside the stochastic domain. -/
theorem frame_entries (j : Fin 7) (a b : Letter) :
    (1/8 : ℝ) ≤ sourceMatrix (frameParams j) a b ∧
      sourceMatrix (frameParams j) a b ≤ (3/8 : ℝ) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [frameParams, sourceMatrix, operator, toStates, fromStates, unit, Pi.single_apply]

theorem frame_strict (j : Fin 7) : Strict (frameParams j) := by
  intro a b
  exact lt_of_lt_of_le (by norm_num) (frame_entries j a b).1

theorem operator_decomposition (p : Params) (x : Vec) :
    operator p x = ∑ j : Fin 7, operatorWeights p j • elementary j x := by
  ext i
  fin_cases i <;>
    simp [operator, operatorWeights, elementary, input, output, unit, Fin.sum_univ_succ] <;> ring

theorem elementary_interpolation (i : Fin 7) (x : Vec) :
    elementary i x = ∑ j : Fin 7, frameWeights i j • positiveFrame j x := by
  ext a
  fin_cases i <;> fin_cases a <;>
    norm_num [elementary, input, output, unit, frameWeights, positiveFrame,
      frameParams, operator, Fin.sum_univ_succ] <;> ring

theorem multiplicationCoefficient_table (a b : Letter) :
    multiply (unit a) (unit b) =
      fun c => multiplicationCoefficient a b c := rfl

theorem unit_coordinate (a b : Letter) : unit a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b; simp [unit]
  · simp [unit, h, Ne.symm h]

theorem unit_nonzero (a : Letter) : unit a ≠ 0 := by
  intro h
  have he := congrFun h a
  simpa [unit] using he

/-- Absorbing a stem matrix into the root distribution preserves every expectation. -/
theorem root_absorption (M : Matrix4) (p f : Vec) :
    (∑ i, p i * (∑ j, M i j * f j)) =
      ∑ j, (∑ i, p i * M i j) * f j := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem absorbed_root_normalized (M : Matrix4) (hM : Balanced M) (p : Vec)
    (hp : ∑ i, p i = 1) : (∑ j, ∑ i, p i * M i j) = 1 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hM.1, mul_one]
  exact hp

theorem absorbed_root_nonnegative (M : Matrix4) (hM : ∀ i j, 0 ≤ M i j)
    (p : Vec) (hp : ∀ i, 0 ≤ p i) (j : Letter) : 0 ≤ ∑ i, p i * M i j :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hM i j))

/-- Converting a linear relation to nucleotide conditional expectations is exact. -/
theorem toStates_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → Vec) (i : Letter) :
    toStates (∑ a, c a • x a) i = ∑ a, c a * toStates (x a) i := by
  fin_cases i <;>
    simp [toStates, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]

end TransversionCount
