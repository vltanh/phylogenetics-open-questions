import EvolutionaryDistortion.Obstructions

noncomputable section
namespace EvolutionaryDistortion

variable {I : Type*} [Fintype I] [Nonempty I]

theorem tropical_perturbation (u v u' v' : I → ℝ) (l₁ r₁ l₂ r₂ : ℝ)
    (hu : ∀ i, l₁ ≤ u' i-u i ∧ u' i-u i ≤ r₁)
    (hv : ∀ i, l₂ ≤ v' i-v i ∧ v' i-v i ≤ r₂) :
    |tropical u' v'-tropical u v| ≤ (r₁-l₁)+(r₂-l₂) := by
  have h₁ : tropical u' v' ≤ tropical u v+(r₁-l₁)+(r₂-l₂) := by
    apply spread_le
    intro i j
    have h := sub_le_spread (fun k => u k-v k) i j
    change _ ≤ tropical u v at h
    have hiu := hu i
    have hju := hu j
    have hiv := hv i
    have hjv := hv j
    linarith
  have h₂ : tropical u v ≤ tropical u' v'+(r₁-l₁)+(r₂-l₂) := by
    apply spread_le
    intro i j
    have h := sub_le_spread (fun k => u' k-v' k) i j
    change _ ≤ tropical u' v' at h
    have hiu := hu i
    have hju := hu j
    have hiv := hv i
    have hjv := hv j
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem relative_log_bounds (p p' : I → ℝ) (δ : ℝ) (hδ : δ<1)
    (hp : ∀ i, 0 < p i) (he : RelativeError δ p p') :
    ∀ i, Real.log (1-δ) ≤ Real.log (p' i)-Real.log (p i) ∧
      Real.log (p' i)-Real.log (p i) ≤ Real.log (1+δ) := by
  intro i
  have hminus : 0 < 1-δ := by linarith
  have hp' : 0 < p' i := (mul_pos hminus (hp i)).trans_le (he i).1
  have hplus : 0 < 1+δ := by
    have h := hp'.trans_le (he i).2
    exact (mul_pos_iff_of_pos_right (hp i)).mp h
  have h₁ := Real.log_le_log (mul_pos hminus (hp i)) (he i).1
  have h₂ := Real.log_le_log hp' (he i).2
  rw [Real.log_mul (ne_of_gt hminus) (ne_of_gt (hp i))] at h₁
  rw [Real.log_mul (ne_of_gt hplus) (ne_of_gt (hp i))] at h₂
  constructor <;> linarith

/-- The deterministic error constant is optimal without further covariance constraints. -/
theorem relative_noise_bound (p q p' q' : I → ℝ) (δ : ℝ) (hδ : δ<1)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hep : RelativeError δ p p') (heq : RelativeError δ q q') :
    |hilbert p' q'-hilbert p q| ≤ 2*noiseWidth δ := by
  have h := tropical_perturbation (fun i => Real.log (p i)) (fun i => Real.log (q i))
    (fun i => Real.log (p' i)) (fun i => Real.log (q' i))
    (Real.log (1-δ)) (Real.log (1+δ)) (Real.log (1-δ)) (Real.log (1+δ))
    (relative_log_bounds p p' δ hδ hp hep) (relative_log_bounds q q' δ hδ hq heq)
  change |hilbert p' q'-hilbert p q| ≤ _ at h
  dsimp [noiseWidth]
  linarith

theorem invert_calibration (d observed truth a b E : ℝ)
    (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (hcal : a*d ≤ truth ∧ truth ≤ b*d) (herr : |observed-truth| ≤ E) :
    max 0 ((observed-E)/b) ≤ d ∧ d ≤ (observed+E)/a := by
  have he := abs_le.mp herr
  constructor
  · apply max_le hd
    apply (div_le_iff₀ hb).mpr
    nlinarith
  · apply (le_div_iff₀ ha).mpr
    nlinarith

/-- A directly usable deterministic confidence interval from noisy mode correlations. -/
theorem calibrated_noise_interval {J : Type*} [Fintype J] [Nonempty J]
    (M : RateMixture J) (L H δ : ℝ) (hLH : L<H) (hδ : δ<1)
    (hpositive : 0 < M.effective H)
    (u v p' q' : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u=finiteMax v)
    (hep : RelativeError δ (M.mass ∘ u) p') (heq : RelativeError δ (M.mass ∘ v) q') :
    max 0 ((hilbert p' q'-2*noiseWidth δ)/M.effective L) ≤ tropical u v ∧
      tropical u v ≤ (hilbert p' q'+2*noiseWidth δ)/M.effective H := by
  have hcal := mixture_distance_bounds M L H hLH u v hu hv hdiam
  have herr := relative_noise_bound (M.mass ∘ u) (M.mass ∘ v) p' q' δ hδ
    (fun i => mass_pos M (u i)) (fun i => mass_pos M (v i)) hep heq
  exact invert_calibration _ _ _ _ _ _ (tropical_nonneg u v) hpositive
    (hpositive.trans_le (effective_antitone M hLH.le)) hcal herr

theorem noise_bound_sharp (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ<1) :
    RelativeError δ (cherry 1 1) (cherry (1+δ) (1-δ)) ∧
    RelativeError δ (cherry 1 1) (cherry (1-δ) (1+δ)) ∧
    hilbert (cherry (1+δ) (1-δ)) (cherry (1-δ) (1+δ))=2*noiseWidth δ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i=0 <;> constructor <;> simp [cherry, hi] <;> linarith
  · intro i
    by_cases hi : i=0 <;> constructor <;> simp [cherry, hi] <;> linarith
  · change tropical (Real.log ∘ cherry (1+δ) (1-δ))
      (Real.log ∘ cherry (1-δ) (1+δ))=2*noiseWidth δ
    rw [map_cherry, map_cherry, tropical_cherries_full]
    have hm : 0 < 1-δ := by linarith
    have hlog : Real.log (1-δ) ≤ Real.log (1+δ) :=
      Real.log_le_log hm (by linarith)
    rw [abs_of_nonneg (by linarith)]
    unfold noiseWidth
    ring

end EvolutionaryDistortion
