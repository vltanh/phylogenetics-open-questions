module

public import InversionMoments.ProcessDefs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


abbrev History (n L : ℕ) := List (Fin n × Fin L)

def applyHistory {n L : ℕ} (X : Order n) (h : History n L) :=
  h.foldl (fun Y e => invert e.1 (e.2.val+1) Y) X

noncomputable def eventProbability {n L : ℕ} (eta : Fin L → ℝ)
    (e : Fin n × Fin L) : ℝ := eta e.2 / (n * exposure eta)

def permitted {n L : ℕ} (eta : Fin L → ℝ) (h : History n L) :=
  ∀ e ∈ h, 0 < eventProbability eta e

noncomputable def sequenceWeight {n L : ℕ} (eta : Fin L → ℝ) (h : History n L) :=
  (h.map (eventProbability eta)).prod

noncomputable def editCost {n L : ℕ} (eta : Fin L → ℝ) (h : History n L) :=
  (h.map fun e => -Real.log (eventProbability eta e)).sum

def bestCost {n L : ℕ} (eta : Fin L → ℝ) (X Y : Order n) (d : ℝ) :=
  (∃ h : History n L, permitted eta h ∧ applyHistory X h = Y ∧ editCost eta h = d) ∧
  ∀ h : History n L, permitted eta h → applyHistory X h = Y → d ≤ editCost eta h

end InversionMoments
