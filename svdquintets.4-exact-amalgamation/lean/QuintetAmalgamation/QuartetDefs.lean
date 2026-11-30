import Mathlib

/-! Minimal quartet-side target definition closure. Proof-only kernel and minimum
constructions intentionally remain in QuartetReduction. -/

-- BEGIN SHARED QUARTET DEFINITIONS
namespace QuintetAmalgamation.QuartetReduction

noncomputable section
open scoped BigOperators

abbrev Scores := Fin 15 → ℝ

def word : Fin 15 → Fin 5 → Fin 5 :=
  ![![1, 2, 0, 3, 4], ![1, 3, 0, 2, 4], ![1, 4, 0, 2, 3],
    ![0, 2, 1, 3, 4], ![0, 3, 1, 2, 4], ![0, 4, 1, 2, 3],
    ![0, 1, 2, 3, 4], ![0, 3, 2, 1, 4], ![0, 4, 2, 1, 3],
    ![0, 1, 3, 2, 4], ![0, 2, 3, 1, 4], ![0, 4, 3, 1, 2],
    ![0, 1, 4, 2, 3], ![0, 2, 4, 1, 3], ![0, 3, 4, 1, 2]]

def center (i : Fin 15) : Fin 5 := word i 2

def leftCherry (i : Fin 15) : Finset (Fin 5) := {word i 0, word i 1}

def rightCherry (i : Fin 15) : Finset (Fin 5) := {word i 3, word i 4}

def restrictQuartet (i : Fin 15) (missing : Fin 5) : Finset (Finset (Fin 5)) :=
  if missing = center i then {leftCherry i, rightCherry i}
  else if missing ∈ leftCherry i then
    {(leftCherry i).erase missing ∪ {center i}, rightCherry i}
  else {leftCherry i, (rightCherry i).erase missing ∪ {center i}}

def quartet (j : Fin 15) : Finset (Finset (Fin 5)) :=
  {leftCherry j, rightCherry j}

def neighbors : Fin 15 → Fin 5 → Fin 15 :=
  ![![0, 3, 6, 11, 14], ![1, 4, 8, 9, 13], ![2, 5, 7, 10, 12],
    ![0, 3, 6, 10, 13], ![1, 4, 7, 9, 14], ![2, 5, 8, 11, 12],
    ![0, 3, 6, 9, 12], ![2, 4, 7, 10, 14], ![1, 5, 8, 11, 13],
    ![1, 4, 6, 9, 12], ![2, 3, 7, 10, 13], ![0, 5, 8, 11, 14],
    ![2, 5, 6, 9, 12], ![1, 3, 8, 10, 13], ![0, 4, 7, 11, 14]]

def incidence : Matrix (Fin 15) (Fin 15) ℝ := fun i j =>
  if j = neighbors i 0 ∨ j = neighbors i 1 ∨ j = neighbors i 2 ∨
     j = neighbors i 3 ∨ j = neighbors i 4 then 1 else 0

def transfer (a : Scores) (i : Fin 15) : ℝ :=
  a (neighbors i 0) + a (neighbors i 1) + a (neighbors i 2) +
    a (neighbors i 3) + a (neighbors i 4)

def blockSum (w : Scores) : Fin 5 → ℝ :=
  ![w 0 + w 1 + w 2, w 3 + w 4 + w 5, w 6 + w 7 + w 8,
    w 9 + w 10 + w 11, w 12 + w 13 + w 14]

def Balanced (w : Scores) : Prop := ∀ c, blockSum w c = blockSum w 0

def inverse (w : Scores) (i : Fin 15) : ℝ :=
  (transfer w i - 2 * w i) / 3 - 4 * blockSum w 0 / 15

def expandedScores (w : Scores) : Scores :=
  incidence.mulVec (incidence.transpose.mulVec w)

def counterexample : Scores := ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def blockShift (a : Scores) (d : Fin 5 → ℝ) : Scores :=
  fun j => a j + d (center j)

end
end QuintetAmalgamation.QuartetReduction
-- END SHARED QUARTET DEFINITIONS
