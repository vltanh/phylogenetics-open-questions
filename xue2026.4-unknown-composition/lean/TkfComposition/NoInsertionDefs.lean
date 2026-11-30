import TkfComposition.Defs

noncomputable section

namespace TkfComposition

/-- Third count factorial cumulant of the same rational family product. -/
def thirdCount (M a β c p d : ℝ) : ℝ :=
  2 * (a * slopeOne β c p d ^ 3 + (M - a) * slopeZero β c p d ^ 3 +
    M * (c * p) ^ 3)

/-- The actual third jet of one projected count-family PGF. -/
def countFamilyJet (c p u : ℝ) : LengthJet :=
  LengthJet.mul (LengthJet.affine u) (LengthJet.geometric (c * p))

def rootCountJet {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) : List α → LengthJet
  | [] => LengthJet.unit
  | s :: ss => LengthJet.mul
      (countFamilyJet c p (if s = i then slopeOne β c p d else slopeZero β c p d))
      (rootCountJet i β c p d ss)

def noBirthObservable (M a β p d : ℝ) : ℝ × ℝ × ℝ :=
  (meanCount M a β 0 p d, secondCount M a β 0 p d, thirdCount M a β 0 p d)

def noBirthRootObservable {α : Type*} [DecidableEq α]
    (i : α) (β p d : ℝ) (root : List α) : ℝ × ℝ × ℝ :=
  ((rootCountJet i β 0 p d root).n, (rootCountJet i β 0 p d root).second,
    (rootCountJet i β 0 p d root).third)

/-- Unnormalized variance and third central moment of the ancestor slopes. -/
def noBirthSpread (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ := -M * o.2.1 - o.1 ^ 2
def noBirthSkew (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  M ^ 2 * o.2.2 / 2 + 3 * M * o.1 * o.2.1 + 2 * o.1 ^ 3

def recoverNoBirthDecay (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (noBirthSkew M o ^ 2 + 4 * noBirthSpread M o ^ 3) /
    (M * noBirthSpread M o)

def recoverNoBirthCount (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  (M - noBirthSkew M o / (noBirthSpread M o * recoverNoBirthDecay M o)) / 2

def recoverNoBirthComposition (M β : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  (o.1 - recoverNoBirthCount M o * recoverNoBirthDecay M o) /
    (M * (β - recoverNoBirthDecay M o))

end TkfComposition
