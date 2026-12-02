import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ShimodairaWeights

abbrev Scores (d : ℕ) := Fin d → ℝ

noncomputable def standardNormal : Measure ℝ :=
  gaussianReal 0 1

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

-- Three scores with standard deviations 0, 1, and s.
noncomputable def tripleLaw (s : ℝ) : Measure (Scores 3) :=
  Measure.map (fun z : Scores 2 => fun i : Fin 3 =>
    if i = 0 then 0 else if i = 1 then z 0 else s * z 1) (standardProduct 2)

inductive Method where
  | mc
  | ms

noncomputable def tripleSD (s : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1 else s

noncomputable def cutoffScale (s : ℝ) (method : Method) (i j : Fin 3) : ℝ :=
  match method with
  | .mc => 1
  | .ms => Real.sqrt ((tripleSD s i)^2 + (tripleSD s j)^2)

noncomputable def tripleRetention (s : ℝ) (method : Method)
    (mean : Scores 3) (i : Fin 3) (cut : ℝ) : ℝ :=
  (tripleLaw s).real {z | ∀ j, j ≠ i →
    z j + mean j - (z i + mean i) ≤ cut * cutoffScale s method i j}

noncomputable def tripleCutoff (s p : ℝ) (method : Method) (i : Fin 3) : ℝ :=
  sInf {cut | p ≤ tripleRetention s method (fun _ => 0) i cut}

noncomputable def tripleExpected (s p : ℝ) (method : Method) (mean : Scores 3) : ℝ :=
  ∑ i, tripleRetention s method mean i (tripleCutoff s p method i)

def meanPrecise (a : ℝ) : Scores 3 := fun i => if i = 1 then a else 0

def meanNoisy (b s : ℝ) : Scores 3 := fun i => if i = 2 then b * s else 0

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
