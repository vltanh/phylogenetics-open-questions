module

public import CasterGTR.Paths

/-! # The pair correlation of one mode on a species tree with variable rates -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Caster Finset
open Real (exp exp_pos exp_add)

namespace CasterGTR.Calibration

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : SpeciesTree X)
  {ρ : MSCRateField X} {k : ℝ}

/-- Mean decay along a gene path. -/
def decay (ρ : MSCRateField X) (k : ℝ) (a b : X) :=
  ∫ t, exp (-k * distance σ ρ a b t) ∂expMeasure 1

/-- A factor for the length between one sampled tip and the species root. -/
def terminal (ρ : MSCRateField X) (k : ℝ) (a : X) :=
  exp (-k * height σ ρ a (speciesHeight σ univ))

/-- Measure height from the species root, with negative values below the root. -/
def common (ρ : MSCRateField X) (k : ℝ) (a b : X) (t : ℝ) :=
  exp (-(2*k) * (height σ ρ a (speciesHeight σ {a,b} + t) -
    height σ ρ a (speciesHeight σ univ)))

def similarity (ρ : MSCRateField X) (k : ℝ) (a b : X) :=
  ∫ t, common σ ρ k a b t ∂expMeasure 1

variable (hρ : IsRateLaw (Measure.dirac ()) (fun _ => ρ))

include hρ

theorem decay_factor (k : ℝ) (a b : X) :
    decay σ ρ k a b = terminal σ ρ k a * terminal σ ρ k b * similarity σ ρ k a b := by
  unfold decay terminal similarity
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  have he := height_diff σ hρ a b (speciesHeight_mono σ (subset_univ _))
    (le_add_of_nonneg_right ht)
  unfold distance common
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination k * he

private theorem common_integrable (hk : 0 ≤ k) (a b : X) :
    Integrable (common σ ρ k a b) (expMeasure 1) := by
  have hm : Measurable (common σ ρ k a b) := by
    have hh := measurable_height σ hρ a
    unfold common
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (common σ ρ k a b 0) ?_
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  rw [Real.norm_eq_abs, common, abs_of_pos (exp_pos _), common, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left
    (sub_le_sub ((height_strictMono σ hρ a).monotone
      (add_le_add_right ht _)) le_rfl) (by linarith)

theorem similarity_pos (hk : 0 ≤ k) (a b : X) :
    0 < similarity σ ρ k a b := by
  have hi := common_integrable σ hρ hk a b
  have hu : Function.support (common σ ρ k a b) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (exp_pos _).ne'
  exact (integral_pos_iff_support_of_nonneg_ae (f := common σ ρ k a b)
    (ae_of_all _ fun _ => (exp_pos _).le) hi).mpr (by simp [hu])

theorem decay_pos (hk : 0 ≤ k) (a b : X) : 0 < decay σ ρ k a b := by
  rw [decay_factor σ hρ]
  exact mul_pos (mul_pos (exp_pos _) (exp_pos _)) (similarity_pos σ hρ hk a b)

omit hρ in
theorem decay_symm (k : ℝ) (a b : X) : decay σ ρ k a b = decay σ ρ k b a := by
  unfold decay distance
  simp only [pair_comm a b, add_comm]

theorem similarity_symm (k : ℝ) (a b : X) : similarity σ ρ k a b = similarity σ ρ k b a := by
  have he := decay_symm (ρ := ρ) σ k a b
  rw [decay_factor σ hρ, decay_factor σ hρ, mul_comm (terminal σ ρ k a)] at he
  exact mul_left_cancel₀ (mul_pos (exp_pos _) (exp_pos _)).ne' he

theorem similarity_le (hk : 0 ≤ k) (a b c : X)
    (h : speciesHeight σ {a,b} ≤ speciesHeight σ {a,c}) :
    similarity σ ρ k a c ≤ similarity σ ρ k a b := by
  refine integral_mono_ae (common_integrable σ hρ hk a c)
    (common_integrable σ hρ hk a b) (ae_of_all _ fun t => ?_)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sub_le_sub ((height_strictMono σ hρ a).monotone (add_le_add_left h t)) le_rfl)
    (by linarith))

theorem similarity_lt (hk : 0 < k) (a b c : X)
    (h : speciesHeight σ {a,b} < speciesHeight σ {a,c}) :
    similarity σ ρ k a c < similarity σ ρ k a b := by
  let g := fun t => common σ ρ k a b t - common σ ρ k a c t
  have hp (t : ℝ) : 0 < g t := by
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
      (sub_lt_sub_right ((height_strictMono σ hρ a) (add_lt_add_left h t)) _)
      (by linarith)))
  have h1 := common_integrable σ hρ hk.le a b
  have h2 := common_integrable σ hρ hk.le a c
  have hu : Function.support g = Set.univ := Set.eq_univ_of_forall fun t => (hp t).ne'
  unfold similarity
  rw [← sub_pos, ← integral_sub h1 h2]
  exact (integral_pos_iff_support_of_nonneg_ae (f := g)
    (ae_of_all _ fun t => (hp t).le) (h1.sub h2)).mpr (by simp [hu])

omit hρ in
theorem similarity_zero : similarity σ ρ 0 = fun _ _ => 1 := by
  funext a b
  simp [similarity, common]

end CasterGTR.Calibration
