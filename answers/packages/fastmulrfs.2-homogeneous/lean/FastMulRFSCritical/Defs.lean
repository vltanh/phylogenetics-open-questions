module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace FastMulRFSCritical

noncomputable section

def endpointPGF (duration z : ℝ) : ℝ :=
  1 - (1 - z) / (1 + duration * (1 - z))

def nonemptyMass (duration retention : ℝ) : ℝ :=
  retention / (1 + duration * retention)

def geometricRatio (duration retention : ℝ) : ℝ :=
  (duration * retention) / (1 + duration * retention)

def pendantSurvival (C : ℝ) : ℝ := 1 / (1 + C ^ (6 : ℕ))

def outgroupSurvival (C : ℝ) : ℝ :=
  1 / (1 + C ^ (5 : ℕ) + C ^ (6 : ℕ))

def singletonRetention (C : ℝ) : ℝ :=
  6 * pendantSurvival C * (1 - pendantSurvival C) ^ (5 : ℕ)

def fifthMoment (L : ℝ) : ℝ :=
  1 + 30 * L + 150 * L ^ (2 : ℕ) + 240 * L ^ (3 : ℕ) + 120 * L ^ (4 : ℕ)

def shortError (C : ℝ) : ℝ := 22 / C ^ (20 : ℕ)

def ungatedLower (C : ℝ) : ℝ :=
  let s := pendantSurvival C
  let g := outgroupSurvival C
  let u := singletonRetention C
  let t := nonemptyMass (C ^ (5 : ℕ)) u
  let z := geometricRatio (C ^ (5 : ℕ)) u
  t * z ^ (5 : ℕ) * ((1 - z) / 972 - z) -
    2 * (shortError C + 15 * s ^ (2 : ℕ) + g * t * z ^ (2 : ℕ))

/-- The expanded outgroup contributes at most twice the previous outgroup
error bound. This formula uses its convenient uniform bound 2 / C^6. -/
def expandedLower (C : ℝ) : ℝ :=
  let s := pendantSurvival C
  let u := singletonRetention C
  let t := nonemptyMass (C ^ (5 : ℕ)) u
  let z := geometricRatio (C ^ (5 : ℕ)) u
  t * z ^ (5 : ℕ) * ((1 - z) / 972 - z) -
    2 * (shortError C + 15 * s ^ (2 : ℕ) + (2 / C ^ (6 : ℕ)) * t * z ^ (2 : ℕ))

def completeLower (C : ℝ) : ℝ :=
  let s := pendantSurvival C
  let l := C ^ (5 : ℕ)
  let u := singletonRetention C
  let t := nonemptyMass l u
  let z := geometricRatio l u
  t * z ^ (5 : ℕ) * (5 * (1 - z) / 3888 - z) -
    2 * (shortError C + 15 * s ^ (6 : ℕ) * fifthMoment l)

end
end FastMulRFSCritical
