module

public import SpectralRecovery.SiteData
public import SpectralRecovery.Switch

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Switch
noncomputable section
open scoped Classical

open Lane

theorem individual_sign (a : ℝ) (i : Fin 4) (j : Fin 3) :
    pushSign j a i = a * sign j i := by
  fin_cases i <;> fin_cases j <;>
    simp [pushSign,transition,sign,Fin.sum_univ_succ]
  ring

theorem paired_sign (i : Fin 4) : sign 0 i * sign 1 i = sign 2 i ∧
    sign 2 i * sign 2 i = 1 := by
  fin_cases i <;> norm_num [sign]

/-- `lem:signs` Jukes–Cantor contrasts on a cherry and outgroup give the product of all edge attenuations. -/
theorem site_score (a b c : ℝ) (i : Fin 4) : cherryScore a b c i = a^2*b*c := by
  have h (j : Fin 4) : transition b i j * (pushSign 0 a j * pushSign 1 a j) =
      a^2 * (transition b i j * sign 2 j) := by
    rw [individual_sign,individual_sign,← (paired_sign j).1]
    ring
  unfold cherryScore
  simp_rw [h,← Finset.mul_sum]
  change a^2 * pushSign 2 b i * pushSign 2 c i = _
  rw [individual_sign,individual_sign]
  linear_combination a^2*b*c*(paired_sign i).2

theorem mate_involution : Function.Involutive mate := by
  unfold Function.Involutive
  decide +kernel

theorem mate_mode : ∀ p, mode (mate p) = mode p := by
  decide +kernel

theorem mode_count : ∀ m : Mode, m ≠ .regular → (Finset.univ.filter (fun p => mode p = m)).card = 6 := by
  decide +kernel

/-- `lem:sitegroups` The ordinary calendars coincide under the route pairing. The exceptional calendars have an early and a late pair. -/
theorem mode_calendar : ∀ p : Triple, classCheck p = true := by
  decide +kernel

end
end SpectralRecovery.Switch
