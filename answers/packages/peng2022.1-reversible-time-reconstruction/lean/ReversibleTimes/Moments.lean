module

public import ReversibleTimes.Model

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ReversibleTimes

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem mean_add (π f g : κ → ℝ) :
    mean π (fun i => f i + g i) = mean π f + mean π g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

omit [DecidableEq κ] in
theorem mean_const_mul (π f : κ → ℝ) (a : ℝ) :
    mean π (fun i => a * f i) = a * mean π f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem transport_formula (π f : κ → ℝ) (decay t : ℝ) (i : κ) :
    transport π decay t f i =
      mean π f + Real.exp (-decay * t) * (f i - mean π f) := by
  have he : ∀ j, f81Transition π decay t i j * f j =
      π j * f j + Real.exp (-decay * t) * (if j = i then f j else 0) -
        Real.exp (-decay * t) * (π j * f j) := by
    intro j
    by_cases h : i = j
    · subst j
      simp [f81Transition]
      ring
    · simp [f81Transition, h, Ne.symm h]
      ring
  unfold transport
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [mean]
  ring

theorem transport_centered (π f : κ → ℝ) (hf : mean π f = 0)
    (decay t : ℝ) (i : κ) : transport π decay t f i = Real.exp (-decay * t) * f i := by
  rw [transport_formula, hf]
  ring

theorem transport_const_mul (π f : κ → ℝ) (decay t a : ℝ) (i : κ) :
    transport π decay t (fun j => a * f j) i = a * transport π decay t f i := by
  rw [transport_formula, transport_formula, mean_const_mul]
  ring

/-- Literal F81 pruning on a three-tip gene tree; no coalescent moment is assumed. -/
theorem gene_triple_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay T₁ T₂ : ℝ) :
    geneTriple π f decay T₁ T₂ =
      Real.exp (-decay * (T₁ + 2 * T₂)) * mean π (fun i => (f i)^3) := by
  have hsquare : (fun s => (transport π decay T₁ f s)^2) =
      (fun s => (Real.exp (-decay * T₁))^2 * (f s)^2) := by
    funext s
    rw [transport_centered π f hf]
    ring
  have houter : ∀ r,
      transport π decay (T₂ - T₁) (fun s => (transport π decay T₁ f s)^2) r *
        transport π decay T₂ f r =
      ((Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂)) *
        ((mean π (fun s => (f s)^2) * (1 - Real.exp (-decay * (T₂ - T₁)))) * f r +
          Real.exp (-decay * (T₂ - T₁)) * (f r)^3) := by
    intro r
    rw [hsquare, transport_const_mul, transport_formula, transport_centered π f hf]
    ring
  unfold geneTriple
  simp_rw [houter]
  rw [mean_const_mul, mean_add, mean_const_mul, mean_const_mul, hf]
  have he : (Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂) *
      Real.exp (-decay * (T₂ - T₁)) = Real.exp (-decay * (T₁ + 2 * T₂)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂) *
        Real.exp (-decay * (T₂ - T₁))) * mean π (fun s => (f s)^3) := by ring
    _ = _ := by rw [he]

theorem early_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    earlyObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * earlyHistory decay θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f decay (t₁ + x) (t₂ + y) =
      (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
        Real.exp (-(2 * decay) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -decay * (t₁ + x + 2 * (t₂ + y)) =
        -decay * (t₁ + 2 * t₂) + -decay * x + -(2 * decay) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₁ + x) (t₂ + y)) =
      (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
        tailTransform (coalescentRate θ) (2 * decay) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
            Real.exp (-(2 * decay) * y))) =
        (fun y => (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * decay) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold earlyObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
          tailTransform (coalescentRate θ) (2 * decay))) =
      (fun x => (m * Real.exp (-decay * (t₁ + 2 * t₂)) *
        tailTransform (coalescentRate θ) (2 * decay)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) * Real.exp (-decay * x))) := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul]
  dsimp [m, earlyHistory, finiteTransform]
  ring

theorem late_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    lateObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * lateHistory decay θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f decay (t₂ + x) (t₂ + x + y) =
      (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
        Real.exp (-(2 * decay) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -decay * (t₂ + x + 2 * (t₂ + x + y)) =
        -3 * decay * t₂ + -(3 * decay) * x + -(2 * decay) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₂ + x) (t₂ + x + y)) =
      (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
        tailTransform (coalescentRate θ) (2 * decay) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
            Real.exp (-(2 * decay) * y))) =
        (fun y => (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * decay) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold lateObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        ((m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
          tailTransform (coalescentRate θ) (2 * decay))) =
      (fun x => (m * Real.exp (-3 * decay * t₂) *
        tailTransform (coalescentRate θ) (2 * decay)) *
        ((3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
          Real.exp (-(3 * decay) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  dsimp [m, lateHistory, tailTransform]
  ring

/-- The exact population triple moment is proved from the two nested history integrals. -/
theorem triple_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * tripleMode decay θ t₁ t₂ := by
  rw [tripleObservation, early_observation_exact π f hf, late_observation_exact π f hf,
    ← mul_add, ← tripleHistory, triple_history_exact hdecay hθ]

theorem indicator_mean (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (indicatorContrast π i) = 0 := by
  unfold mean indicatorContrast
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul, hπ, one_mul, sub_self]

theorem indicator_second (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^2) = π i * (1 - π i) := by
  have he : ∀ j, π j * (indicatorContrast π i j)^2 =
      (if j = i then π j * (1 - 2 * π i) else 0) + π j * (π i)^2 := by
    intro j
    by_cases hj : j = i <;> simp [indicatorContrast, hj]
    ring
  unfold mean
  simp_rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hπ, one_mul]
  ring

theorem indicator_third (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^3) =
      π i * (1 - π i) * (1 - 2 * π i) := by
  have he : ∀ j, π j * (indicatorContrast π i j)^3 =
      (if j = i then π j * (1 - 3 * π i + 3 * (π i)^2) else 0) - π j * (π i)^3 := by
    intro j
    by_cases hj : j = i <;> simp [indicatorContrast, hj] <;> ring
  unfold mean
  simp_rw [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hπ, one_mul]
  ring

/-- At least three positive-frequency states guarantee a nonzero third contrast. -/
theorem exists_third_contrast (π : κ → ℝ) (hπ : ∑ i, π i = 1)
    (hpos : ∀ i, 0 < π i) (hcard : 3 ≤ Fintype.card κ) :
    ∃ i, mean π (indicatorContrast π i) = 0 ∧
      0 < mean π (fun j => (indicatorContrast π i j)^2) ∧
      0 < mean π (fun j => (indicatorContrast π i j)^3) := by
  have hex : ∃ i, π i < 1 / 2 := by
    by_contra hn
    push Not at hn
    have hs : (Fintype.card κ : ℝ) * (1 / 2) ≤ ∑ i, π i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i hi => hn i)
    have hc : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hcard
    rw [hπ] at hs
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, indicator_mean π hπ i, ?_, ?_⟩
  · rw [indicator_second π hπ]
    exact mul_pos (hpos i) (by linarith)
  · rw [indicator_third π hπ]
    exact mul_pos (mul_pos (hpos i) (by linarith)) (by linarith)

/-- This explains the excluded binary-symmetric case; no stronger nonidentifiability is claimed. -/
theorem binary_symmetric_third_zero (f : Fin 2 → ℝ)
    (hf : mean (fun _ : Fin 2 => (1 / 2 : ℝ)) f = 0) :
    mean (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i => (f i)^3) = 0 := by
  have hs : f 1 = -f 0 := by
    simp [mean, Fin.sum_univ_two] at hf
    linarith
  simp [mean, Fin.sum_univ_two, hs]
  ring

end ReversibleTimes
