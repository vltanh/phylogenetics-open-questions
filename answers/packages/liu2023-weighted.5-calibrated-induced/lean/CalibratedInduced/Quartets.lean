module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem raw_quartet_reversal
    (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      ∀ q : Quartet, q ≠ 1 →
        let w := fun r : Quartet => if r = 1 then 1 else 1 - η
        quartetScore (quartetMass u 0) w 1 < quartetScore (quartetMass u 0) w q := by
  refine ⟨1 - η / 4,by linarith [hη.2],by linarith [hη.1],?_⟩
  intro q hq
  fin_cases q
  · norm_num [quartetScore,quartetMass,Fin.sum_univ_succ]
    nlinarith [hη.1]
  · exact (hq rfl).elim
  · norm_num [quartetScore,quartetMass,Fin.sum_univ_succ]
    nlinarith [hη.1, hη.2]

theorem unknown_selection
    (truth rival : Quartet) (hne : truth ≠ rival) :
    let trueLaw := quartetMass (3 / 4) truth
    let rivalLaw := quartetMass (3 / 4) rival
    let propensity := fun p : Quartet → ℝ => fun q => 1 / (8 * p q)
    trueLaw truth > trueLaw rival ∧ rivalLaw rival > rivalLaw truth ∧
    (∀ q, 0 < propensity trueLaw q ∧ propensity trueLaw q ≤ 1 ∧
      0 < propensity rivalLaw q ∧ propensity rivalLaw q ≤ 1) ∧
    selectedLaw trueLaw (propensity trueLaw) = selectedLaw rivalLaw (propensity rivalLaw) ∧
    selectedLaw trueLaw (propensity trueLaw) none = 5 / 8 := by
  have norm (t q : Quartet) :
      0 < 1 / (8 * quartetMass (3 / 4) t q) ∧
      1 / (8 * quartetMass (3 / 4) t q) ≤ 1 ∧
      quartetMass (3 / 4) t q * (1 / (8 * quartetMass (3 / 4) t q)) = 1 / 8 := by
    unfold quartetMass
    split <;> norm_num
  let law (q : Option Quartet) := if q = none then (5/8 : ℝ) else 1/8
  have he (t : Quartet) :
      selectedLaw (quartetMass (3 / 4) t) (fun q => 1 / (8 * quartetMass (3 / 4) t q)) =
        law := by
    funext q
    cases q with
    | none =>
        simp only [selectedLaw, fun q => (norm t q).2.2]
        norm_num [law,Quartet]
    | some q => exact (norm t q).2.2
  refine ⟨?_,?_,fun q => ⟨(norm truth q).1,(norm truth q).2.1,(norm rival q).1,
    (norm rival q).2.1⟩, (he truth).trans (he rival).symm,congrFun (he truth) none⟩
  all_goals norm_num [quartetMass,hne,hne.symm]

end CalibratedInduced
