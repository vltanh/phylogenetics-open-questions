import BentLikelihood.Minima
import BentLikelihood.StarModel

noncomputable section
open Set MeasureTheory
namespace BentLikelihood

theorem source_logs_bent {κ q m d : ℝ} (hκ : 0 < κ) (P : TwoArmProfile κ q m d) :
    StarBent κ sourceRadii (sourceLogs P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · simpa [sourceRadii, sourceLogs] using! P.u_conc
    · simpa [sourceRadii, sourceLogs] using! P.v_conc
    · simpa [sourceRadii, sourceLogs] using!
        (concaveOn_const (s := Icc (0 : ℝ) 0) (P.u 0) (convex_Icc 0 0))
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sourceLogs, P.origin]
  · intro i j hij a ha b hb
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    fin_cases i <;> fin_cases j <;> simp only [sourceRadii] at hs ht <;> norm_num at *
    · have h := (secant_bound_iff hκ hs.1 ht.1).mp (P.bend s hs t ht)
      simpa [sourceLogs, ← P.origin] using h
    · have h := (secant_bound_iff hκ ht.1 hs.1).mp (P.bend t ht s hs)
      simpa [sourceLogs, ← P.origin] using bend_pair_symm h

theorem source_density_common_origin {κ q m d : ℝ} (P : TwoArmProfile κ q m d) :
    ∀ i j, supportedDensity sourceRadii (sourceLogs P) i 0 =
      supportedDensity sourceRadii (sourceLogs P) j 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [supportedDensity, sourceRadii, sourceLogs, P.origin]

theorem source_density_zero_unused {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 0 < t) : supportedDensity sourceRadii (sourceLogs P) 2 t = 0 := by
  simp [supportedDensity, sourceRadii, not_le.mpr ht, ht.ne']

theorem source_density_zero_tail {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 1 < t) (i : Fin 3) : supportedDensity sourceRadii (sourceLogs P) i t = 0 := by
  fin_cases i <;> simp [supportedDensity, sourceRadii, not_le.mpr ht, show ¬ t ≤ 0 by linarith, show t ≠ 0 by linarith]

theorem source_density_interval_mass {κ q m d : ℝ} (P : TwoArmProfile κ q m d)
    (hrem : P.remainder = 0) :
    (∫ t in (0 : ℝ)..1, supportedDensity sourceRadii (sourceLogs P) 0 t +
      supportedDensity sourceRadii (sourceLogs P) 1 t) = densityMass P.u P.v P.remainder := by
  rw [densityMass, hrem, add_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  simp [supportedDensity, sourceRadii, sourceLogs, ht']

theorem source_density_normalized {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1)
    (hm : m = -Real.log (branchMass δ q d)) :
    let P : TwoArmProfile κ q m d := envelopeProfile hκ hrel
    StarBent κ sourceRadii (sourceLogs P) ∧
      (∫ t in (0 : ℝ)..1, supportedDensity sourceRadii (sourceLogs P) 0 t +
        supportedDensity sourceRadii (sourceLogs P) 1 t) = 1 := by
  dsimp only
  refine ⟨source_logs_bent (by linarith) _, ?_⟩
  rw [source_density_interval_mass _ rfl]
  subst m
  exact envelope_normalized δ q d

end BentLikelihood
