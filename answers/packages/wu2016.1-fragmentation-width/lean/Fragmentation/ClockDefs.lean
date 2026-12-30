module

public import Fragmentation.Defs

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

/-- Total pair rate. -/
def pairs (a : ℕ) : ℝ := (a.choose 2 : ℝ)

/-- Entry s+d, exit s, survival x. -/
def kernel (x : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => x ^ (s.choose 2)
  | d+1 => (kernel x s d - kernel x (s+1) d) / (pairs (s+d+1) - pairs s)

def clock (s d : ℕ) (t : ℝ) : ℝ := kernel (Real.exp (-t)) s d

/-- Density of a prescribed first pair event at time u. -/
def survival (a : ℕ) (u : ℝ) : ℝ := Real.exp (pairs a * (-u))

/-- Integrate over the first pair time, with survival after the last event. -/
def waiting (s : ℕ) : ℕ → ℝ → ℝ
  | 0, t => survival s t
  | d+1, t => ∫ u in 0..t, survival (s+d+1) u * waiting s d (t-u)

def history (x : ℝ) (a d : ℕ) : ℝ := if d < a then kernel x (a-d) d else 0

def eventIntegral (t : ℝ) (a d : ℕ) : ℝ := if d < a then waiting (a-d) d t else 0

end Fragmentation
