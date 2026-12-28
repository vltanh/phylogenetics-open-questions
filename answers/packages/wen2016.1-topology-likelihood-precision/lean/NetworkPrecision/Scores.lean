module

public import NetworkPrecision.Relative
public import NetworkPrecision.Precision

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

lemma expectation (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) :
    (∫ u, f (gene N t γ u) ∂noiseLaw n (Fintype.card X)) = mean N t γ f := by
  let S := fun g => {u | gene N t γ u = g}
  have m (g) : MeasurableSet (S g) := reads_gene N t γ (· = g)
  have a (u) : f (gene N t γ u) = ∑ g, (S g).indicator (fun _ => f g) u := by
    simp [Set.indicator, S]
  simp_rw [a]
  rw [integral_finsetSum _ (fun g _ => (integrable_const _).indicator (m g))]
  exact sum_congr rfl fun g _ => integral_indicator_const (f g) (m g)

lemma expected_range {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) :
    (∫ w, f w ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  have hi := Integrable.of_mem_Icc _ _ hm.aemeasurable (ae_of_all μ hb)
  exact ⟨integral_nonneg (fun w => (hb w).1), by
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun w => (hb w).2)⟩

/-- `thm:tails` Two-sided additive and relative tails for any bounded score. -/
theorem Proof.weighted_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1)
    (s : ℕ) (hs : 0 < s) (z : ℝ) (hz : 0 < z ∧ z < 1) :
    mean N t γ f ∈ Set.Icc (0 : ℝ) 1 ∧
    risk N t γ f s z ≤ 2 * Real.exp (-((s:ℝ) * (2*z^2))) ∧
    risk N t γ f s (mean N t γ f * z) ≤
      2 * Real.exp (-((s:ℝ) * (z^2/(z+2) * mean N t γ f))) := by
  have m := (reads_gene N t γ).measurable f
  have h (w) : f (gene N t γ w) ∈ Set.Icc (0:ℝ) 1 := hf _
  have r := expected_range (noiseLaw n (Fintype.card X)) m h
  have a := additive_exp (noiseLaw n (Fintype.card X)) m h (s := s) (by positivity) hz.1
  have b := relative_exp m h r.1 (s := s) (by positivity) hz
  rw [expectation] at a b r
  exact ⟨r,a,b⟩

lemma mean_half (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) (f : Clades X → ℝ) :
    mean N t (fun _ => 1/2) f = scoreMean N t f := by
  simp only [mean, scoreMean, mass_half]

lemma failure_half (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (f : Clades X → ℝ) (s : ℕ) (d : ℝ) (r : Bool) :
    failureMass N t f s d r = risk N t (fun _ => 1/2) f s
      (if r then mean N t (fun _ => 1/2) f * d else d) := by
  simp only [risk, statistic, gene_half, mean_half, failureMass]

/-- `cor:additive` Additive error reaches the prescribed confidence. -/
theorem Proof.additive_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (_hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (f : Clades X → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1)
    (s : ℕ) (eps delta : ℝ) (heps : 0 < eps ∧ eps < 1) (hdelta : 0 < delta ∧ delta < 1)
    (hs : Real.log (2 / delta) / (2 * eps ^ 2) ≤ (s : ℝ)) :
    failureMass N length f s eps false ≤ delta := by
  have hp := heps.1
  have hs' : 0 < (s:ℝ) := lt_of_lt_of_le
    (div_pos (delta_log hdelta) (by positivity)) hs
  have k := Proof.weighted_sampling N length (fun _ => 1/2) f hf s
    (by exact_mod_cast hs') eps heps
  rw [failure_half]
  exact k.2.1.trans (delta_bound hdelta ((div_le_iff₀ (by positivity)).mp hs))

/-- `cor:indicator` A mass floor controls the relative sample budget. -/
theorem Proof.indicator_relative_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (_hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) (pStar : ℝ) (hp : 0 < pStar ∧ pStar ≤ topologyMass N length g)
    (s : ℕ) (zeta delta : ℝ) (hzeta : 0 < zeta ∧ zeta < 1)
    (hdelta : 0 < delta ∧ delta < 1)
    (hs : 3 * Real.log (2 / delta) / (zeta ^ 2 * pStar) ≤ (s : ℝ)) :
    failureMass N length (fun tree => if tree = g then 1 else 0) s zeta true ≤ delta := by
  let f : Clades X → ℝ := fun tree => if tree = g then 1 else 0
  have hf (y) : 0 ≤ f y ∧ f y ≤ 1 := by unfold f; split <;> norm_num
  have h := hp.1
  have z := hzeta.1
  have hs' : 0 < (s:ℝ) := lt_of_lt_of_le
    (div_pos (mul_pos (by norm_num) (delta_log hdelta)) (by positivity)) hs
  have k := Proof.weighted_sampling N length (fun _ => 1/2) f hf s
    (by exact_mod_cast hs') zeta hzeta
  rw [failure_half]
  apply k.2.2.trans (delta_bound hdelta ?_)
  have eq : mean N length (fun _ => 1/2) f = topologyMass N length g := by
    rw [mean_half]
    simp [f, scoreMean]
  rw [eq]
  have le := (div_le_iff₀ (by positivity)).mp hs
  calc
    _ ≤ s * (zeta^2/3 * pStar) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [hzeta.2])) hp.2 h.le (by positivity)) hs'.le

end
end NetworkPrecision
