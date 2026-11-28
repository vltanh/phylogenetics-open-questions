import Patterns
import Mathlib.Probability.Distributions.Gamma

/-! Independent descriptions of the forest and partition tables, the Laplace
transform of the continuous gamma density, and the three-taxon boundary. -/
namespace F81
open Set Real MeasureTheory ProbabilityTheory

/-- Time is in gamma-scaled units: the positive latent rate has shape α and rate 1. -/
theorem gamma_survival (p α t : ℝ) (ha : 0 < α) (ht : 0 ≤ t) :
    p + (1-p) * (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) = survival p α t := by
  have hu : 0 < 1+t := by linarith
  have h : (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) =
      ∫ x : ℝ in Ioi 0, (1/Gamma α) * (x^(α-1) * exp (-((1+t)*x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    simp only [gammaPDFReal, if_pos hx.le, one_rpow, one_mul]
    rw [show -((1+t)*x) = -x + -(t*x) by ring, Real.exp_add]; ring
  rw [h, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hu]
  unfold survival
  rw [Real.div_rpow zero_le_one hu.le, Real.one_rpow, Real.rpow_neg hu.le]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hu α).ne']

/-- Deleting edge i separates these leaves from their complement. -/
def shore : Fin 5 → Leaf → Bool := ![fun l => l == 0, fun l => l == 1,
  fun l => l == 2, fun l => l == 3, fun l => decide (l < 2)]

/-- A block requires an edge exactly when it contains leaves on both shores. -/
def required (j : Part) (i : Fin 5) : Bool :=
  decide (∃ l : Leaf, shore i l ≠ shore i (rep j l))

theorem forestLength_is_cut_sum (g : Geometry) (j : Part) :
    forestLength g j = ∑ i : Fin 5, if required j i then ![g.a,g.b,g.c,g.d,g.e] i else 0 := by
  fin_cases j <;> simp [forestLength, Fin.sum_univ_succ, required, shore, rep, Fin.exists_fin_succ, add_assoc]

/-- A true partition k connects every block demanded by partition j. -/
def refines (j k : Part) : Bool := decide (∀ l, rep k l = rep k (rep j l))

theorem cumulative_is_connectivity (w : Part → ℝ) (j : Part) :
    cumulative w j = ∑ k : Part, if refines j k then w k else 0 := by
  fin_cases j <;> simp [cumulative, Fin.sum_univ_succ, refines, rep, Fin.forall_fin_succ, add_assoc]

set_option maxRecDepth 4096 in
theorem exact_cumulative (w : Part → ℝ) : exactWeights (cumulative w) = w := by
  funext i; fin_cases i <;> simp [cumulative, exactWeights] <;> ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- Every equivalence partition encoded by its least block representatives
occurs in the table used by the coloring map. -/
theorem partitions_complete : ∀ v : Leaf → Leaf, (∀ l, v l ≤ l ∧ v (v l) = v l) →
    ∃ j, rep j = v := by decide

/-- On an equilateral tripod, these two moments determine all partition weights. -/
noncomputable def tripodMoments (p α x : ℝ) := (survival p α (2*x), survival p α (3*x))

theorem sharp_tripod : tripodMoments (31/76) 1 (19/7) = ((1/2, 121/256) : ℝ × ℝ) ∧
    tripodMoments (7/16) 2 1 = ((1/2, 121/256) : ℝ × ℝ) := by
  norm_num [tripodMoments, survival, Real.rpow_neg_one, Real.rpow_neg, Real.rpow_two]

end F81
