module
public import CamusCollapse.Experiment
public import CamusCollapse.Risk
public import CamusCollapse.Threshold
public import CamusCollapse.Phase
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


theorem comparison (t : ℝ) (f : Vector) (i j : Label) :
    f i - f j > t * (f i + f j) ↔ 0 < gap t f i j := by
  unfold gap
  constructor <;> intro h <;> linarith

theorem scaleInvariant (a t : ℝ) (f : Vector) (S : Finset Label) (ha : 0 < a) :
    allKeep t (fun i => a * f i) S ↔ allKeep t f S := by
  have h (i j : Label) : gap t (fun i => a * f i) i j = a * gap t f i j := by
    unfold gap
    ring
  simp only [allKeep, ranked, keep, h, mul_le_mul_iff_right₀ ha, gt_iff_lt,
    mul_pos_iff_of_pos_left ha]

theorem validChannels :
    channel helpHigh helpWrong ∧ channel harmHigh harmWrong := by
  constructor
  all_goals
    refine ⟨?_,fun _ => by ring, ?_, ⟨?_,?_⟩⟩
    · intro i
      fin_cases i <;> norm_num [helpHigh,harmHigh,trueLaw,helpWrong,harmWrong]
    · norm_num [Fin.sum_univ_succ,helpHigh,harmHigh,trueLaw]
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ,estimated,helpHigh,harmHigh,trueLaw,
        helpWrong,harmWrong]
    · norm_num [Fin.sum_univ_succ,estimated,helpHigh,harmHigh,trueLaw,helpWrong,harmWrong]

theorem opposite_calibrated_examples :
    networkLaw = trueLaw ∧
    keepAlways (estimated helpHigh helpWrong) {0} ∧ keepAlways helpHigh {0, 1} ∧
    keepAlways (estimated harmHigh harmWrong) {0, 1} ∧ keepAlways harmHigh {0} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext q
    fin_cases q <;> norm_num [trueLaw,networkLaw,mscLaw]
  · apply (single_iff _ _ (by norm_num) (by norm_num) validChannels.1.2.2.2.1).mpr
    norm_num [single,gap,estimated,helpHigh,helpWrong,trueLaw,Fin.sum_univ_succ]
  · apply (pair_iff _ _ (by norm_num) (by norm_num) (fun i => (validChannels.1.1 i).1)).mpr
    norm_num [paired,gap,helpHigh,trueLaw]
  · apply (pair_iff _ _ (by norm_num) (by norm_num) validChannels.2.2.2.2.1).mpr
    norm_num [paired,gap,estimated,harmHigh,harmWrong,trueLaw,Fin.sum_univ_succ]
  · apply (single_iff _ _ (by norm_num) (by norm_num) (fun i => (validChannels.2.1 i).1)).mpr
    norm_num [single,gap,harmHigh]

end CamusCollapse
