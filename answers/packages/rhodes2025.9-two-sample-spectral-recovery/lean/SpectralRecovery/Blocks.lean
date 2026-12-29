module

public import SpectralRecovery.Moment

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Sequence

theorem pattern_continuous (w : List Bool) :
    Continuous (fun z => patternProbability z w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
      simp only [patternProbability]
      apply Continuous.mul _ ih
      cases b <;> simp [matchProbability] <;> fun_prop

variable {f g : ℝ → ℝ} {ν : ℝ}

theorem signed_tests (hf : Integrable f) (hg : Integrable g)
    (hs : ∀ t < 0, f t = 0) (ht : ∀ t < 0, g t = 0) (hν : 0 < ν)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ t, (f - g) t * φ (Real.exp (-ν*t))) = 0 ↔
    (∫ t, f t * φ (Real.exp (-ν*t))) = ∫ t, g t * φ (Real.exp (-ν*t)) := by
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (test_integrable hf hs hν hφ) (test_integrable hg ht hν hφ),
    sub_eq_zero]

theorem signed_support (hs : ∀ t < 0, f t = 0) (ht : ∀ t < 0, g t = 0) :
    ∀ t < 0, (f - g) t = 0 := fun t h => by simp [hs t h, ht t h]

theorem signed_pattern_step
    (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (w : List Bool)
    (hz : ∀ b : Bool, (∫ t, f t * (φ (Real.exp (-ν*t)) *
      patternProbability (Real.exp (-ν*t)) (b::w))) = 0) (a b : ℝ) :
    (∫ t, f t * (φ (Real.exp (-ν*t)) *
      ((matchProbability (Real.exp (-ν*t)) false * a +
       matchProbability (Real.exp (-ν*t)) true * b) *
       patternProbability (Real.exp (-ν*t)) w))) = 0 := by
  let G := fun (s : Bool) (t : ℝ) => f t * (φ (Real.exp (-ν*t)) *
    patternProbability (Real.exp (-ν*t)) (s::w))
  have hi (s : Bool) : Integrable (G s) := test_integrable hf hs hν
    (hφ.mul (pattern_continuous (s::w)))
  have he (t : ℝ) (z : ℝ) : f t * (φ z *
        ((matchProbability z false * a + matchProbability z true * b) *
         patternProbability z w)) =
      f t * (φ z * patternProbability z (false::w)) * a +
      f t * (φ z * patternProbability z (true::w)) * b := by
    simp only [patternProbability]
    ring
  simp_rw [he]
  rw [integral_add ((hi false).mul_const a) ((hi true).mul_const b),
    integral_mul_const, integral_mul_const, hz false, hz true]
  ring

/-- `lem:linked` A complete mask law determines all lower clock moments. -/
theorem mask_moments
    (hf : Integrable f) (hs : ∀ t < 0, f t = 0) (hν : 0 < ν)
    (L : ℕ) (hz : ∀ w : List Bool, w.length = L → maskLaw f ν w = 0)
    (k : ℕ) (hk : k ≤ L) : (∫ t, f t * Real.exp (-ν*t)^k) = 0 := by
  have hall : ∀ n : ℕ, ∀ w : List Bool, n + w.length ≤ L →
      (∫ t, f t * (Real.exp (-ν*t)^n * patternProbability (Real.exp (-ν*t)) w)) = 0 := by
    intro n
    induction n with
    | zero =>
        have aux : ∀ d : ℕ, ∀ w : List Bool, d + w.length = L → maskLaw f ν w = 0 := by
          intro d
          induction d with
          | zero => simpa using hz
          | succ d ih =>
              intro w hw
              have hstep := signed_pattern_step hf hs hν (fun _ => 1) continuous_const w
                (fun b => by simp only [one_mul]; exact ih (b::w) (by simp only [List.length_cons]; omega)) 1 1
              simpa only [maskLaw, mul_one, match_kernel_normalized, one_mul] using hstep
        intro w hw
        simp only [pow_zero, one_mul]
        exact aux (L - w.length) w (by omega)
    | succ n ih =>
        intro w hw
        have hstep := signed_pattern_step hf hs hν (fun z => z^n)
          (continuous_id.pow n) w (fun b => ih (b::w) (by simp only [List.length_cons]; omega))
          (matchScore false) (matchScore true)
        simpa only [centered_match_mean, pow_succ, mul_assoc] using hstep
  simpa [patternProbability] using hall k [] (by simpa using hk)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem profile_signed_moment (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hν : 0 < ν) (k : ℕ) :
    (∫ t, (profileDensity E - profileDensity F) t * Real.exp (-ν*t)^k) = 0 ↔
      profileSamples ν (flatten E) k = profileSamples ν (flatten F) k := by
  rw [← profile_power_integral E hE hν k, ← profile_power_integral F hF hν k]
  exact signed_tests (profile_integrable E hE) (profile_integrable F hF)
    (fun _ h => profile_zero_neg E hs h) (fun _ h => profile_zero_neg F ht h) hν
    (φ := fun z => z^k) (by fun_prop)

theorem same_profile_samples (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hν : 0 < ν) {L : ℕ}
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w)
    (k : ℕ) (hk : k ≤ L) :
    profileSamples ν (flatten E) k = profileSamples ν (flatten F) k := by
  have he := profile_integrable E hE
  have hf := profile_integrable F hF
  have he' : ∀ t < 0, profileDensity E t = 0 := fun _ h => profile_zero_neg E hs h
  have hf' : ∀ t < 0, profileDensity F t = 0 := fun _ h => profile_zero_neg F ht h
  apply (profile_signed_moment E F hE hF hs ht hν k).mp
  exact mask_moments (he.sub hf) (signed_support he' hf') hν L
    (fun w hw => (signed_tests he hf he' hf' hν (pattern_continuous w)).mpr (hz w hw)) k hk

/-- `lem:moments` Equality of all integer clock samples identifies the pair density at every common continuity point outside the event sets. -/
theorem all_samples_profile (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hν : 0 < ν)
    (hz : profileSamples ν (flatten E) = profileSamples ν (flatten F))
    (t : ℝ) (h : t ∉ profileEndpoints E ∪ profileEndpoints F) :
    profileDensity E t = profileDensity F t := by
  have hl : t ∉ profileEndpoints E := fun hm => h (Finset.mem_union_left _ hm)
  have hr : t ∉ profileEndpoints F := fun hm => h (Finset.mem_union_right _ hm)
  exact sub_eq_zero.mp (clock_moment_unique
    ((profile_integrable E hE).sub (profile_integrable F hF))
    (signed_support (fun _ hn => profile_zero_neg E hs hn) (fun _ hn => profile_zero_neg F ht hn))
    hν (fun k => (profile_signed_moment E F hE hF hs ht hν k).mpr (congrFun hz k))
    ((profile_continuous E hl).sub (profile_continuous F hr)))

end
end SpectralRecovery
