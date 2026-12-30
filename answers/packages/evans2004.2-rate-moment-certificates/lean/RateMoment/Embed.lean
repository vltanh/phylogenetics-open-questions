module

public import RateMoment.LawDefs
public import RateMoment.Features

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory

variable {ι : Type} [Fintype ι]

def atomic (w r : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (r i)

theorem integrable_atomic (w r : ι → ℝ) (h : ℝ → ℝ) : Integrable h (atomic w r) :=
  integrable_finsetSum_measure.mpr (fun _ _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem atomic_average (w r : ι → ℝ) (hw : supported w r) (h : ℝ → ℝ) :
    (∫ x, h x ∂atomic w r) = average w r h := by
  rw [atomic, integral_finsetSum_measure
    (integrable_finsetSum_measure.mp (integrable_atomic w r h))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw.1 i),smul_eq_mul]

theorem atomic_admissible (d : ℕ) (w r : ι → ℝ) (hw : supported w r) :
    admissible d (atomic w r) := by
  refine ⟨⟨?_⟩,?_,fun _ _ => integrable_atomic _ _ _⟩
  · simp [atomic,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.1 i),hw.2.1]
  · rw [ae_iff,atomic,sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases (hw.1 i).eq_or_lt with h0 | hp
    · simp [← h0]
    · simp [Measure.dirac_apply,hw.2.2 i hp]

theorem atomic_tripod (w r : ι → ℝ) (hw : supported w r) (u : ℝ) :
    lawTripod (atomic w r) u = tripod w r u := by
  funext x y z
  exact atomic_average w r hw _

theorem identified_of_laws {d : ℕ} {h : ℝ → ℝ} (hh : identifiedLaws d h) : identified d h := by
  intro ι κ _ _ w r v s u t hw hv hu ht hm hf
  rw [← atomic_average _ _ hw, ← atomic_average _ _ hv]
  apply hh _ _ u t (atomic_admissible _ _ _ hw) (atomic_admissible _ _ _ hv)
    hu ht _ _ (integrable_atomic _ _ _) (integrable_atomic _ _ _)
  · intro k hk
    rw [lawMoment,lawMoment,atomic_average _ _ hw,atomic_average _ _ hv]
    exact hm _ hk
  · rwa [atomic_tripod _ _ hw,atomic_tripod _ _ hv]

end RateMoment
