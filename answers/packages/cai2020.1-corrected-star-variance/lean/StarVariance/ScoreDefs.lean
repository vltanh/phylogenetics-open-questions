module

public import StarVariance.TwoDemeDefs

@[expose] public section
namespace StarVariance

abbrev Reward := Counts → ℚ

def avg (m : ℕ) (f : Reward) := singleWalk uniform f m zeroCounts

def couple (m : ℕ) (r : ℚ) (f : Reward) :=
  pairWalk (correlationJoint r) (fun x y => f x * f y) m zeroCounts zeroCounts

def smooth (f : Reward) (x : Counts) :=
  (f (inc x 0) + f (inc x 1) + f (inc x 2))/3

def tilt (f : Reward) (x : Counts) :=
  (2 * f (inc x 0) - f (inc x 1) - f (inc x 2))/3

def score (m : ℕ) (x : Counts) : ℚ := 3 * (x 0 : ℚ) - m

def degreeOne (m : ℕ) (f : Reward) :=
  avg m fun x => score m x * f x

def kernelTwo (m : ℕ) (x : Counts) :=
  (score m x)^2 - score m x - 2 * m

def degreeTwo (m : ℕ) (f : Reward) :=
  avg m fun x => kernelTwo m x * f x

def pearsonExcess (m : ℕ) (x : Counts) : ℚ :=
  3 * (∑ i, (x i : ℚ)^2) - (m : ℚ)^2 - 2*m

def reject (m : ℕ) (t : ℚ) := indicator (pearsonRule m t)

def prob (m : ℕ) (t : ℚ) := avg m (reject m t)

def tail (ε t : ℚ) (m : ℕ) (x : Counts) : ℚ :=
  if 0 ≤ ε * score m x ∧ t ≤ (score m x)^2 then 1 else 0

def coordinate (m : ℕ) (j : Fin 3) (x : Counts) : ℚ :=
  (3*(x j : ℚ)-m)^2 - (3*(x j : ℚ)-m) - 2*m

end StarVariance
