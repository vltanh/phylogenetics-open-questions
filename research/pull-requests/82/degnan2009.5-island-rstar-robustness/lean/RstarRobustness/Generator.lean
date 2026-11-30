import RstarRobustness.Defs

namespace RstarRobustness

theorem generator_contrast (d c m : ℝ) (x : Mass) (i j : Triple) :
    pairRate d c m x i - pairRate d c m x j =
      -(decayRate d c m) * (x.pair i - x.pair j) := by
  unfold pairRate decayRate
  ring

theorem absorption_contrast (c : ℝ) (x : Mass) (i j : Triple) :
    absorptionRate c x i - absorptionRate c x j = c * (x.pair i - x.pair j) := by
  unfold absorptionRate
  ring

theorem mass_conservation (d c m : ℝ) (x : Mass) :
    togetherRate d c m x + sum3 (pairRate d c m x) + apartRate d c m x +
      sum3 (absorptionRate c x) = 0 := by
  unfold togetherRate pairRate apartRate absorptionRate sum3
  ring

/-- Elementary integrating-factor proof. The all-real extension is legitimate
for the matrix exponential of a constant generator. Only t >= 0 is interpreted
as population time. -/
theorem scalar_decay {f : ℝ → ℝ} {k : ℝ}
    (h : ∀ t, HasDerivAt f (-k * f t) t) (t : ℝ) :
    f t = f 0 * Real.exp (-k * t) := by
  let g : ℝ → ℝ := fun u => f u * Real.exp (k * u)
  have hg : ∀ u, HasDerivAt g 0 u := by
    intro u
    have he := ((hasDerivAt_id u).const_mul k).exp
    convert (h u).mul he using 1 <;> dsimp [g] <;> ring
  have hconst := is_const_of_deriv_eq_zero
    (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) t 0
  have hprod : f t * Real.exp (k * t) = f 0 := by
    simpa [g] using hconst
  have hexp : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    f t = f t * (Real.exp (k * t) * Real.exp (-k * t)) := by rw [hexp]; ring
    _ = (f t * Real.exp (k * t)) * Real.exp (-k * t) := by ring
    _ = f 0 * Real.exp (-k * t) := by rw [hprod]

theorem scalar_absorption {f g : ℝ → ℝ} {k c : ℝ} (hk : k ≠ 0)
    (hf : ∀ t, HasDerivAt f (-k * f t) t)
    (hg : ∀ t, HasDerivAt g (c * f t) t) (t : ℝ) :
    g t - g 0 = c / k * (1 - Real.exp (-k * t)) * f 0 := by
  let h : ℝ → ℝ := fun u => g u + c / k * f u
  have hh : ∀ u, HasDerivAt h 0 u := by
    intro u
    convert (hg u).add ((hf u).const_mul (c / k)) using 1
    · rfl
    · field_simp [hk]
      <;> ring
  have hconst := is_const_of_deriv_eq_zero
    (fun u => (hh u).differentiableAt) (fun u => (hh u).deriv) t 0
  have hdec := scalar_decay hf t
  dsimp [h] at hconst
  rw [hdec] at hconst
  linarith

theorem epoch_contrast {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (i j : Triple) (t : ℝ) :
    (x t).pair i - (x t).pair j =
        attenuation d c m t * ((x 0).pair i - (x 0).pair j) ∧
    (z t i - z t j) - (z 0 i - z 0 j) =
        epochBias d c m t * ((x 0).pair i - (x 0).pair j) := by
  have hf : ∀ u, HasDerivAt (fun v => (x v).pair i - (x v).pair j)
      (-(decayRate d c m) * ((x u).pair i - (x u).pair j)) u := by
    intro u
    simpa only [generator_contrast] using (h.1 u i).sub (h.1 u j)
  have hg : ∀ u, HasDerivAt (fun v => z v i - z v j)
      (c * ((x u).pair i - (x u).pair j)) u := by
    intro u
    simpa only [absorption_contrast] using (h.2 u i).sub (h.2 u j)
  constructor
  · simpa [attenuation, mul_comm] using scalar_decay hf t
  · simpa [epochBias, attenuation] using scalar_absorption hk hf hg t

theorem finished_from_contrasts (z w : Triple → ℝ) (b : ℝ)
    (h : ∀ i j, z i - z j = b * (w i - w j)) :
    finished z = ancestral b w := by
  funext i
  have h01 := h 0 1
  have h02 := h 0 2
  fin_cases i <;> simp [finished, ancestral, sum3] <;> linarith

theorem homogeneous_law {d c m : ℝ} {x : ℝ → Mass} {z : ℝ → Triple → ℝ}
    (h : PairEvolution d c m x z) (hk : decayRate d c m ≠ 0)
    (hz : ∀ i, z 0 i = 0) (t : ℝ) :
    finished (z t) = ancestral (epochBias d c m t) (x 0).pair := by
  apply finished_from_contrasts
  intro i j
  have he := (epoch_contrast h hk i j t).2
  simpa [hz] using he

theorem physical_epoch_valid {d c m t : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hk : 0 < decayRate d c m) :
    Valid (epoch d c m t) := by
  have hdm : 0 ≤ 2 * d * m := by positivity
  have hcle : c ≤ decayRate d c m := by unfold decayRate; linarith
  have he0 : 0 ≤ attenuation d c m t := le_of_lt (Real.exp_pos _)
  have he1 : attenuation d c m t ≤ 1 := by
    unfold attenuation
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨he0, he1, div_nonneg hc (le_of_lt hk), (div_le_one hk).mpr hcle⟩

end RstarRobustness
