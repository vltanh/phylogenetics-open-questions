module

public import RTDMosaic.ScanDefs

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A I : Type*}

/-- A location-specific penalty for excluded labels. -/
def restricted (c : ℕ → A → ℝ) (μ : ℝ) (ok : ℕ → A → Bool) (i : ℕ) (a : A) : ℝ :=
  c i a + if ok i a then 0 else μ

def regret [Fintype A] [Nonempty A] [DecidableEq A]
    (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) : ℝ :=
  objective c τ n z - best (bellman c τ n)

/-- Count the calibration scores at least as large as a proposed score.
The test index i is excluded. -/
def exceeds [Fintype I] [DecidableEq I] (s : I → ℝ) (i : I) (v : ℝ) : ℕ :=
  ((univ.erase i).filter fun j => v ≤ s j).card

/-- Admissible histories for a test sequence with calibration scores s off i. -/
def region [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [DecidableEq A]
    (s : I → ℝ) (i : I) (k : ℕ) (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) : Prop :=
  k ≤ exceeds s i (regret c τ n z)

end RTDMosaic
