module

public import PosteriorOptimality.Defs

@[expose] public section

namespace PosteriorOptimality

open scoped BigOperators

theorem capacity_symm {I : Type*} (p : I → ℝ) (q : I → I → ℝ) (i j : I) :
    capacity p q i j = capacity p q j i := min_comm _ _

theorem capacity_nonneg {I : Type*} (p : I → ℝ) (q : I → I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i j, 0 ≤ q i j) (i j : I) :
    0 ≤ capacity p q i j :=
  le_min (mul_nonneg (hp i) (hq i j)) (mul_nonneg (hp j) (hq j i))

theorem flow_cap {I : Type*} (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (i j : I) :
    c i j ≤ capacity p q i j := by
  apply le_min (hforward i j)
  rw [hsym i j]
  exact hforward j i

theorem accepted_flow_symm {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y = acceptedFlow a y x := min_comm _ _

theorem accepted_flow_le {X : Type*} (a : X → X → ℝ) (x y : X) :
    acceptedFlow a x y ≤ a x y := min_le_left _ _

theorem blockFlux_mono {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a b : X → X → ℝ)
    (hab : ∀ x y, a x y ≤ b x y) (i j : I) :
    blockFlux model a i j ≤ blockFlux model b i j := by
  unfold blockFlux
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  split_ifs
  · exact hab x y
  · exact le_rfl

theorem blockFlux_symm {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ)
    (ha : ∀ x y, a x y = a y x) (i j : I) :
    blockFlux model a i j = blockFlux model a j i := by
  unfold blockFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [ha y x]
  simp only [and_comm]

/-- Directly usable on finite trans-model MH input; block proposal masses determine capacities. -/
theorem mh_block_capacity {X I : Type*} [Fintype X] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (i j : I) :
    blockFlux model (acceptedFlow a) i j ≤ capacity p q i j := by
  apply flow_cap p q (blockFlux model (acceptedFlow a))
  · exact blockFlux_symm model (acceptedFlow a) (accepted_flow_symm a)
  · intro k l
    calc
      blockFlux model (acceptedFlow a) k l ≤ blockFlux model a k l :=
        blockFlux_mono model (acceptedFlow a) a (accepted_flow_le a) k l
      _ = p k * q k l := hmass k l

/-- Independent posterior proposals saturate each two-way capacity pointwise. -/
theorem posterior_product_flow (a b r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    min (a * r * s) (b * s * r) = min a b * r * s := by
  have ht : 0 ≤ r * s := mul_nonneg hr hs
  rw [show a * r * s = a * (r * s) by ring,
    show b * s * r = b * (r * s) by ring,
    show min a b * r * s = min a b * (r * s) by ring]
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, min_eq_left (mul_le_mul_of_nonneg_right hab ht)]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [min_eq_right hba, min_eq_right (mul_le_mul_of_nonneg_right hba ht)]

theorem flowEnergy_nonneg {I : Type*} [Fintype I] (c : I → I → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (u : I → ℝ) : 0 ≤ flowEnergy c u := by
  unfold flowEnergy
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hc i j) (sq_nonneg _)

/-- Holding/rejection probabilities do not change a Dirichlet energy. -/
theorem flowEnergy_ignore_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (c d : I → I → ℝ) (h : ∀ i j, i ≠ j → c i j = d i j) (u : I → ℝ) :
    flowEnergy c u = flowEnergy d u := by
  unfold flowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · rw [h i j hij]

theorem flowEnergy_mono {I : Type*} [Fintype I] (c d : I → I → ℝ)
    (hcd : ∀ i j, c i j ≤ d i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy d u := by
  unfold flowEnergy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hcd i j) (sq_nonneg _)

theorem flowEnergy_capacity {I : Type*} [Fintype I]
    (p : I → ℝ) (q c : I → I → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hforward : ∀ i j, c i j ≤ p i * q i j) (u : I → ℝ) :
    flowEnergy c u ≤ flowEnergy (capacity p q) u :=
  flowEnergy_mono c (capacity p q) (flow_cap p q c hsym hforward) u

/-- Double counting by a finite model partition is an exact identity, with arbitrary fibers. -/
theorem flowEnergy_compress {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (u : I → ℝ) :
    flowEnergy a (u ∘ model) = flowEnergy (blockFlux model a) u := by
  classical
  unfold flowEnergy blockFlux
  congr 1
  simp_rw [Finset.sum_mul]
  have regroup :
      (∑ i : I, ∑ j : I, ∑ x : X, ∑ y : X,
        (if model x = i ∧ model y = j then a x y else 0) * (u i - u j) ^ 2) =
      ∑ x : X, ∑ y : X, ∑ i : I, ∑ j : I,
        (if model x = i ∧ model y = j then a x y else 0) * (u i - u j) ^ 2 := by
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [regroup]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have split : ∀ i j : I,
      (if model x = i ∧ model y = j then a x y else 0) * (u i - u j) ^ 2 =
      if model x = i then
        (if model y = j then a x y * (u i - u j) ^ 2 else 0) else 0 := by
    intro i j
    by_cases hi : model x = i <;> by_cases hj : model y = j <;> simp [hi, hj]
  simp_rw [split]
  simp [Function.comp_def, eq_comm]

/-- Concrete MH flow transport supplies the energy-order premise of the variational theorem. -/
theorem mh_energy_domination {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (model : X → I) (a : X → X → ℝ) (p : I → ℝ) (q : I → I → ℝ)
    (hmass : ∀ i j, blockFlux model a i j = p i * q i j) (u : I → ℝ) :
    flowEnergy (acceptedFlow a) (u ∘ model) ≤ flowEnergy (capacity p q) u := by
  rw [flowEnergy_compress]
  exact flowEnergy_mono _ _ (mh_block_capacity model a p q hmass) u

end PosteriorOptimality
