module

public import Mathlib

public noncomputable section

namespace MaternalHistory

noncomputable def survival (birth death T : ℝ) : ℝ :=
  if birth = death then 1 / (1 + birth * T)
  else (birth - death) / (birth - death * Real.exp (-(birth - death) * T))

noncomputable def extraCopyProb (birth death T : ℝ) : ℝ :=
  if birth = death then birth * T / (1 + birth * T)
  else birth * (1 - Real.exp (-(birth - death) * T)) / (birth - death * Real.exp (-(birth - death) * T))

noncomputable def positiveGeom (b : ℝ) (copies : ℕ) : ℝ :=
  if copies = 0 then 0 else (1 - b) * b ^ (copies - 1)

noncomputable def lineageMass (birth death T : ℝ) (copies : ℕ) : ℝ :=
  if copies = 0 then 1 - survival birth death T
  else survival birth death T * positiveGeom (extraCopyProb birth death T) copies

noncomputable def daughterAlive (birth death T s : ℝ) : ℝ :=
  Real.exp (-(birth + death) * (T - s))

noncomputable def daughterLost (birth death T s : ℝ) : ℝ :=
  if birth + death = 0 then 0 else death / (birth + death) * (1 - daughterAlive birth death T s)

noncomputable def killingWeight (birth death T U : ℝ) : ℝ :=
  Real.exp (-birth * U + birth * ∫ t in (0 : ℝ)..U, daughterLost birth death T t)

noncomputable def orderedMass (birth death c T : ℝ) (m k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, U =>
    ∫ t in (0 : ℝ)..U, orderedMass birth death c T m k j t *
      daughterAlive birth death T t * Real.exp (-c * (m + k - (j + 1) : ℕ) * t)

noncomputable def terminalMass (birth death c T : ℝ) (j : ℕ) : ℝ :=
  let maternal := if j = 0 then 0 else Real.exp (-death * T) * killingWeight birth death T T *
      birth ^ (j - 1) * orderedMass birth death c T 1 (j - 1) (j - 1) T
  let noMaternal := ∫ U in (0 : ℝ)..T,
      death * Real.exp (-death * U) * killingWeight birth death T U *
        birth ^ j * orderedMass birth death c T 0 j j U
  maternal + noMaternal

noncomputable def pairExposure (birth c T : ℝ) : ℝ :=
  birth * (∫ s in (0 : ℝ)..T, Real.exp (-c * s)) +
    birth ^ 2 * (∫ s in (0 : ℝ)..T, (T - s) * Real.exp (-c * s))

noncomputable def poissonPoint (m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-m) * m ^ n / n.factorial

noncomputable def weightedPoisson (m : ℝ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ)) ^ 4 * poissonPoint m n

end MaternalHistory
