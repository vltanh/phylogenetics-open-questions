import PairwiseInformation.Main

namespace PairwiseInformation

noncomputable section

def reducedWeight (x : Counts) (b : ℝ) (y : Counts) : ℝ :=
  coefficient y * Real.exp (((y.same : ℝ) - x.same) * b)

def partition (s : Finset Counts) (x : Counts) (b : ℝ) : ℝ :=
  ∑ y ∈ s, reducedWeight x b y

def conditional (s : Finset Counts) (x : Counts) (b : ℝ) (y : Counts) : ℝ :=
  reducedWeight x b y / partition s x b

def conditionalMean (s : Finset Counts) (x : Counts) (b : ℝ) : ℝ :=
  ∑ y ∈ s, conditional s x b y * ((y.same : ℝ) - x.same)

def conditionalKL (s : Finset Counts) (x : Counts) (b g : ℝ) : ℝ :=
  ∑ y ∈ s, conditional s x b y *
    Real.log (conditional s x b y / conditional s x g y)

theorem reducedWeight_pos (x y : Counts) (b : ℝ) : 0 < reducedWeight x b y :=
  mul_pos (coefficient_pos y) (Real.exp_pos _)

theorem partition_pos (s : Finset Counts) (hs : s.Nonempty) (x : Counts) (b : ℝ) :
    0 < partition s x b := by
  exact Finset.sum_pos (fun y _ => reducedWeight_pos x y b) hs

theorem conditional_pos (s : Finset Counts) (hs : s.Nonempty) (x y : Counts) (b : ℝ) :
    0 < conditional s x b y :=
  div_pos (reducedWeight_pos x y b) (partition_pos s hs x b)

theorem conditional_sum (s : Finset Counts) (hs : s.Nonempty) (x : Counts) (b : ℝ) :
    (∑ y ∈ s, conditional s x b y) = 1 := by
  unfold conditional
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (partition_pos s hs x b))

theorem conditional_log_ratio (s : Finset Counts) (hs : s.Nonempty)
    (x y : Counts) (b g : ℝ) :
    Real.log (conditional s x b y / conditional s x g y) =
      ((y.same : ℝ) - x.same) * (b-g) +
        Real.log (partition s x g) - Real.log (partition s x b) := by
  have hz := ne_of_gt (partition_pos s hs x b)
  have hw := ne_of_gt (partition_pos s hs x g)
  have hb := ne_of_gt (reducedWeight_pos x y b)
  have hg := ne_of_gt (reducedWeight_pos x y g)
  unfold conditional
  rw [Real.log_div (div_ne_zero hb hz) (div_ne_zero hg hw),
    Real.log_div hb hz, Real.log_div hg hw]
  unfold reducedWeight
  rw [Real.log_mul (ne_of_gt (coefficient_pos y)) (Real.exp_ne_zero _),
    Real.log_mul (ne_of_gt (coefficient_pos y)) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  ring

theorem conditional_KL_formula (s : Finset Counts) (hs : s.Nonempty)
    (x : Counts) (b g : ℝ) :
    conditionalKL s x b g =
      (b-g) * conditionalMean s x b + Real.log (partition s x g) -
        Real.log (partition s x b) := by
  unfold conditionalKL conditionalMean
  simp_rw [conditional_log_ratio s hs]
  simp_rw [mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, conditional_sum s hs]
  simp only [one_mul]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem conditional_fibre_formula (x y : Counts) (h : SameSummary x y) (l : LogProfile) :
    weight l y / (∑ z ∈ fibre x, weight l z) =
      conditional (fibre x) x (contrast l) y := by
  exact conditional_weight_formula (fibre x) x y h
    (fun z hz => (mem_fibre x z).mp hz) l

end

end PairwiseInformation
