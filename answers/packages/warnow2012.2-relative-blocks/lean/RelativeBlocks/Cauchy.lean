module
public import RelativeBlocks.EnergyDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma energy_nonneg (b : ℕ) (x : ℕ → ℝ) : 0 ≤ energy b x := by
  unfold energy
  exact sum_nonneg (fun _ _ => sq_nonneg _)

lemma dot_self (b : ℕ) (x : ℕ → ℝ) : dotBins b x x = energy b x := by
  simp [dotBins,energy,sq]

lemma scaled_cauchy (b k : ℕ) (x y : ℕ → ℝ) :
    |dotBins b x y / k| ≤ Real.sqrt (energy b x / k * (energy b y / k)) := by
  apply Real.abs_le_sqrt
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ x y) (by positivity)

lemma dot_small {α : Type*} {l : Filter α} {b k : α → ℕ} {x y : α → ℕ → ℝ} {v : ℝ}
    (hx : Tendsto (fun p => energy (b p) (x p) / k p) l (𝓝 0))
    (hy : Tendsto (fun p => energy (b p) (y p) / k p) l (𝓝 v)) :
    Tendsto (fun p => dotBins (b p) (x p) (y p) / k p) l (𝓝 0) := by
  have h := (hx.mul hy).sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun p => by
      rw [sub_zero,Real.norm_eq_abs]
      exact scaled_cauchy ..) h)

lemma dot_identity (b : ℕ) (x y u v : ℕ → ℝ) :
    dotBins b u v = dotBins b x y + dotBins b (u-x) y +
      dotBins b (v-y) x + dotBins b (u-x) (v-y) := by
  simp only [dotBins,← sum_add_distrib,Pi.sub_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- `thm:convergence` Vanishing scaled residual energies preserve the limiting dot product. -/
theorem dot_transfer {α : Type*} {l : Filter α} {b k : α → ℕ}
    {x y u v : α → ℕ → ℝ} {a d c : ℝ}
    (hx : Tendsto (fun p => energy (b p) (x p) / k p) l (𝓝 a))
    (hy : Tendsto (fun p => energy (b p) (y p) / k p) l (𝓝 d))
    (hc : Tendsto (fun p => dotBins (b p) (x p) (y p) / k p) l (𝓝 c))
    (hu : Tendsto (fun p => energy (b p) (u p - x p) / k p) l (𝓝 0))
    (hv : Tendsto (fun p => energy (b p) (v p - y p) / k p) l (𝓝 0)) :
    Tendsto (fun p => dotBins (b p) (u p) (v p) / k p) l (𝓝 c) := by
  have h := ((hc.add (dot_small hu hy)).add (dot_small hv hx)).add (dot_small hu hv)
  simp only [add_zero] at h
  exact h.congr' (Filter.Eventually.of_forall fun p => by
    simp only [← add_div,← dot_identity])

lemma energy_transfer {α : Type*} {l : Filter α} {b k : α → ℕ}
    {x u : α → ℕ → ℝ} {a : ℝ}
    (hx : Tendsto (fun p => energy (b p) (x p) / k p) l (𝓝 a))
    (hu : Tendsto (fun p => energy (b p) (u p - x p) / k p) l (𝓝 0)) :
    Tendsto (fun p => energy (b p) (u p) / k p) l (𝓝 a) := by
  simpa only [dot_self] using dot_transfer hx hx (c := a)
    (by simpa only [dot_self] using hx) hu hu

lemma scaled_sqrt (a b : ℝ) (k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a / k * (b / k)) = Real.sqrt (a*b) / k := by
  rw [div_mul_div_comm,Real.sqrt_div (mul_nonneg ha hb),Real.sqrt_mul_self (by positivity)]

/-- `thm:convergence` Normalization by the empirical energies gives a cosine in the unit interval in absolute value. -/
theorem cosine_bound (b : ℕ) (x y : ℕ → ℝ) : |cosine b x y| ≤ 1 := by
  unfold cosine
  by_cases hz : Real.sqrt (energy b x * energy b y) = 0
  · simp [hz]
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_one
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ x y)

end RelativeBlocksProof
