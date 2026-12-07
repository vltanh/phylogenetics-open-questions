module

public import PartitionRates.Conditional

public section

open scoped BigOperators Classical

namespace PartitionRates

noncomputable section

variable {Slot Pattern Parameter : Type*} [Fintype Slot] [Fintype Pattern] [Fintype Parameter]

omit [Fintype Pattern] in
private theorem sample_derivative (p : ℝ → Pattern → ℝ) (coefficient : Slot → ℝ)
    (sample : Slot → Pattern) (hpos : ∀ x, 0 < p 0 x)
    (hdiff : ∀ x, DifferentiableAt ℝ (fun z => p z x) 0) :
    HasDerivAt (fun h => ∏ j, p (coefficient j * h) (sample j))
      (likelihood (p 0) sample *
        ∑ j, coefficient j * deriv (fun z => Real.log (p z (sample j))) 0) 0 := by
  let f (j : Slot) (h : ℝ) := p (coefficient j * h) (sample j)
  let df (j : Slot) := deriv (fun z => p z (sample j)) 0 * coefficient j
  have hj (j : Slot) : HasDerivAt (f j) (df j) 0 := by
    have ho : HasDerivAt (fun z => p z (sample j)) (deriv (fun z => p z (sample j)) 0)
        (coefficient j * id (0 : ℝ)) := by
      simpa only [id, mul_zero] using (hdiff (sample j)).hasDerivAt
    simpa only [f, df, Function.comp_def, id, mul_one] using
      (ho.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (coefficient j)))
  have hp := HasDerivAt.finsetProd (u := Finset.univ) fun j _ => hj j
  convert hp using 1
  · funext h
    simp [f, Finset.prod_apply]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [((hdiff (sample j)).hasDerivAt.log (hpos (sample j)).ne').deriv]
    simp only [f, df, mul_zero, smul_eq_mul]
    unfold likelihood
    rw [← Finset.prod_erase_mul Finset.univ (fun i => p 0 (sample i)) hj]
    field_simp [(hpos (sample j)).ne']

private theorem pool_expectation (pool : Slot → Pattern) (stat : (Slot → Pattern) → ℝ) :
    expected (poolLaw pool) stat =
      (∑ y ∈ allocations pool, stat y) / (allocations pool).card := by
  unfold expected poolLaw normalize
  rw [Finset.sum_div]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ite_mul, zero_mul]
  unfold allocations
  simp only [Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro y _
  split <;> ring

/-- The pooled posterior log-rate score is centered by normalization on the pooled counts. -/
theorem finite_prior_log_derivative
    (prior : Parameter → ℝ) (p : Parameter → ℝ → Pattern → ℝ)
    (coefficient : Slot → ℝ) (pool sample : Slot → Pattern)
    (hprior : ∀ θ, 0 ≤ prior θ) (hnorm : ∑ θ, prior θ = 1)
    (hpos : ∀ θ x, 0 < p θ 0 x)
    (hdiff : ∀ θ x, DifferentiableAt ℝ (fun z => p θ z x) 0)
    (hsample : sample ∈ allocations pool) :
    let score := directionalScore coefficient (posteriorScore prior p pool)
    HasDerivAt
      (fun h => Real.log (normalize (allocations pool)
        (alternativeWeight prior p coefficient h) sample))
      (score sample - expected (poolLaw pool) score) 0 := by
  let stat := directionalScore coefficient (posteriorScore prior p pool)
  let weight (θ : Parameter) := prior θ * likelihood (p θ 0) pool
  let total := ∑ θ, weight θ
  let A (y : Slot → Pattern) (h : ℝ) := alternativeWeight prior p coefficient h y
  let support := allocations pool
  let size : ℝ := support.card
  let D (h : ℝ) := ∑ y ∈ support, A y h
  change HasDerivAt (fun h => Real.log (normalize support (A · h) sample))
    (stat sample - expected (poolLaw pool) stat) 0
  have hsize : 0 < size := by
    change (0 : ℝ) < (support.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨sample, hsample⟩
  have hpriorpos : ∃ θ, 0 < prior θ := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) fun θ _ => hn θ
    linarith
  have htotal : 0 < total := by
    obtain ⟨θ, hθ⟩ := hpriorpos
    have hlike (η : Parameter) : 0 < likelihood (p η 0) pool :=
      Finset.prod_pos fun x _ => hpos η (pool x)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hprior i) (hlike i).le)
      ⟨θ, Finset.mem_univ _, mul_pos hθ (hlike θ)⟩
  have hA (y : Slot → Pattern) (hy : y ∈ support) : A y 0 = total := by
    unfold A total weight alternativeWeight
    simp only [mul_zero]
    exact Finset.sum_congr rfl fun θ _ => by
      exact congrArg (prior θ * ·) (constant_on_allocations (p θ 0) pool hy)
  have hA' (y : Slot → Pattern) (hy : y ∈ support) :
      HasDerivAt (A y) (total * stat y) 0 := by
    have hi (θ : Parameter) :=
      (sample_derivative (p θ) coefficient y (hpos θ) (hdiff θ)).const_mul (prior θ)
    have h := HasDerivAt.sum (u := Finset.univ) fun θ _ => hi θ
    convert h using 1
    · funext h
      simp [A, alternativeWeight, Finset.sum_apply]
    symm
    calc
      _ = ∑ j, ∑ θ, weight θ *
              (coefficient j * deriv (fun z => Real.log (p θ z (y j))) 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro θ _
        dsimp only [weight]
        rw [← Finset.mul_sum, constant_on_allocations (p θ 0) pool hy]
        ring
      _ = _ := by
        unfold stat directionalScore posteriorScore expected pooledPosterior normalize
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.mem_univ, ite_true]
        change _ = total * (coefficient j * ∑ θ, weight θ / total *
          deriv (fun z => Real.log (p θ z (y j))) 0)
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro θ _
        field_simp [htotal.ne']
  have hD : D 0 = size * total := by
    unfold D size
    rw [Finset.sum_congr rfl hA]
    simp
  have hD' : HasDerivAt D (total * ∑ y ∈ support, stat y) 0 := by
    rw [Finset.mul_sum]
    convert HasDerivAt.sum hA' using 1
    funext h
    simp [D, Finset.sum_apply]
  have hD0 : D 0 ≠ 0 := by rw [hD]; exact (mul_pos hsize htotal).ne'
  have hnum : A sample 0 ≠ 0 := (hA sample hsample).symm ▸ htotal.ne'
  have hcond := (((hA' sample hsample).div hD' hD0).log (div_ne_zero hnum hD0))
  convert hcond using 1
  · funext h
    have hm : sample ∈ support := hsample
    simp [normalize, hm, D]
  · simp only [Pi.div_apply]
    rw [pool_expectation, hA sample hsample, hD]
    change stat sample - (∑ y ∈ support, stat y) / size = _
    field_simp [htotal.ne', hsize.ne']

end

end PartitionRates
