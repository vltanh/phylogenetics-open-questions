module
public import QuartetBootstrap.Centered
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

def edge2 (a : Datum) : ℕ := if a.pick = some 2 then a.edge else 0

theorem tip_precision (b : Bool) (i : Taxon) (a : Datum) (h : a ∈ data b) :
    0 ≤ fittedPendant b i a.count ∧ Datum.Close (a.tips i) (fittedPendant b i a.count) := by
  have ok := exact_row h
  refine ⟨ok.nonneg i,?_⟩
  simp only [Datum.Close,abs_le,fittedPendant,ok.select]
  constructor <;> linarith only [(Datum.tip_range (checked h) i).1,(Datum.tip_range (checked h) i).2]

theorem edge_precision (b : Bool) (a : Datum) (h : a ∈ data b) :
    0 ≤ selectedCentral b 2 a.count ∧ Datum.Close (edge2 a) (selectedCentral b 2 a.count) :=
  (exact_row h).central

theorem historical_sd_bounds :
    |fullCentralSD true 2 - 0.10103| < 0.000005 ∧
    |conditionalCentralSD true 2 - 0.09515| < 0.000005 ∧
    |pendantSD true 0 - 0.06750| < 0.000005 ∧
    |pendantSD true 1 - 0.13983| < 0.000005 ∧
    |pendantSD true 2 - 0.06096| < 0.000005 ∧
    |pendantSD true 3 - 0.09548| < 0.000005 ∧
    |fullCentralSD false 2 - 0.09772| < 0.000005 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [fullCentralSD,centered]
    have h := certify_sd true (selectedCentral true 2) edge2 3125 10103 (by decide)
      (by decide) (edge_precision true) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [selected_centered]
    have h := certify_sd true (selectedCentral true 2) edge2 3068 9515 (by decide)
      (by decide) (edge_precision true) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [pendantSD,centered]
    have h := certify_sd true (fittedPendant true 0) (fun a => a.tips 0) 3125 6750 (by decide)
      (by decide) (tip_precision true 0) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [pendantSD,centered]
    have h := certify_sd true (fittedPendant true 1) (fun a => a.tips 1) 3125 13983 (by decide)
      (by decide) (tip_precision true 1) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [pendantSD,centered]
    have h := certify_sd true (fittedPendant true 2) (fun a => a.tips 2) 3125 6096 (by decide)
      (by decide) (tip_precision true 2) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [pendantSD,centered]
    have h := certify_sd true (fittedPendant true 3) (fun a => a.tips 3) 3125 9548 (by decide)
      (by decide) (tip_precision true 3) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · simp only [fullCentralSD,centered]
    have h := certify_sd false (selectedCentral false 2) edge2 3125 9772 (by decide)
      (by decide) (edge_precision false) (by decide +kernel)
    norm_num at h ⊢
    exact h

end QuartetBootstrap
