module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ShimodairaWeights

abbrev Scores (d : ℕ) := Fin d → ℝ

noncomputable def standardNormal : Measure ℝ :=
  gaussianReal 0 1

instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

noncomputable def normalCDF (x : ℝ) : ℝ :=
  standardNormal.real (Set.Iic x)

noncomputable def ratio (h t : ℝ) : ℝ :=
  normalCDF (t - h) / normalCDF t

-- Raw-scale rectangle probability after normalizing each contrast to variance one.
noncomputable def retain {d : ℕ} (law : Measure (Scores d))
    (delta t : Scores d) : ℝ :=
  law.real {z | ∀ i, z i + delta i ≤ t i}

noncomputable def tieProduct {d : ℕ} (t : Scores d) : ℝ :=
  ∏ i, normalCDF (t i)

noncomputable def oneChallenger {d : ℕ} (h t : Scores d) (i : Fin d) : ℝ :=
  tieProduct t * ratio (h i) (t i)

noncomputable def worstChallenger {d : ℕ} (h t : Scores d) : ℝ :=
  sSup (Set.range (oneChallenger h t))

def OnTarget {d : ℕ} (p : ℝ) (t : Scores d) : Prop :=
  p ≤ tieProduct t

def Equalized {d : ℕ} (p : ℝ) (h t : Scores d) : Prop :=
  tieProduct t = p ∧ ∃ eta ∈ Set.Ioo (0 : ℝ) 1, ∀ i, ratio (h i) (t i) = eta

noncomputable def standardProduct (d : ℕ) : Measure (Scores d) :=
  Measure.pi (fun _ : Fin d => standardNormal)

def NormalMargins {d : ℕ} (law : Measure (Scores d)) : Prop :=
  ∀ i : Fin d, Measure.map (fun z : Scores d => z i) law = standardNormal

-- In marginal-probability coordinates a probability cutoff of 1 is inactive.
noncomputable def marginalRetention {d : ℕ} (law : Measure (Scores d))
    (delta u : Scores d) : ℝ :=
  law.real {z | ∀ i, normalCDF (z i + delta i) ≤ u i}

def MarginalFeasible {d : ℕ} (law : Measure (Scores d)) (p : ℝ)
    (u : Scores d) : Prop :=
  (∀ i, u i ∈ Set.Icc p 1) ∧ p ≤ marginalRetention law (fun _ => 0) u

def OnGrid {d : ℕ} (p : ℝ) (bins : ℕ) (u : Scores d) : Prop :=
  ∀ i, ∃ k : ℕ, k ≤ bins ∧ u i = p + (1 - p) * (k : ℝ) / (bins : ℝ)

noncomputable def designRisk {d : ℕ} (law : Measure (Scores d))
    (design : Finset (Scores d)) (u : Scores d) : ℝ :=
  sSup ((fun delta => marginalRetention law delta u) '' (design : Set (Scores d)))

noncomputable def gridConstant {d : ℕ} (design : Finset (Scores d)) : ℝ :=
  sSup ((fun delta : Scores d => ∑ i, Real.exp ((delta i)^2 / 2)) ''
    (design : Set (Scores d)))

end ShimodairaWeights
