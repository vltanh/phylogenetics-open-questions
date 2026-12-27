import Mathlib

noncomputable section

set_option autoImplicit false

namespace FIDTreePruning

open scoped BigOperators Matrix

abbrev Mark := Fin 3
abbrev Consuming := Fin 2

def matchMark : Mark := 0
def insertMark : Mark := 1
def deleteMark : Mark := 2

def parentMark (s : Consuming) : Mark := if s = 0 then matchMark else deleteMark

/-- Metzler (2003), Table 1, in match, insert, delete order. -/
def fidTable (u a rho : ℝ) : Matrix Mark Mark ℝ :=
  let q := 1 - rho
  let z := 1 + u
  !![1 - q * (z - a) / z, q * u / z, q * (1 - a) / z;
     q * a / z, 1 - q / z, q * (1 - a) / z;
     q * u * a / ((1 - a) * z), q * (1 - a * z) / ((1 - a) * z), 1 - q / z]

/-- Sum any number of insertions before the next parent consumption. -/
def parentTransfer (P : Matrix Mark Mark ℝ) : Matrix Consuming Consuming ℝ :=
  fun s t => P (parentMark s) (parentMark t) +
    P (parentMark s) insertMark * P insertMark (parentMark t) / (1 - P insertMark insertMark)

def copyRow (a : ℝ) : Matrix Consuming Consuming ℝ := fun _ t => if t = 0 then a else 1 - a

def swapGap (s : Mark) : Mark :=
  if s = insertMark then deleteMark else if s = deleteMark then insertMark else s

/-- Follow a gap run from a previous mark and end at the following match. -/
def gapPathWeight (P : Matrix Mark Mark ℝ) (previous : Mark) : List Mark → ℝ
  | [] => P previous matchMark
  | mark :: rest => P previous mark * gapPathWeight P mark rest

def dictionarySum {A : Type} (dictionary : Finset A) (kernel message : A → ℝ) : ℝ :=
  ∑ y ∈ dictionary, kernel y * message y

def upperBranch {A : Type} (dictionary : Finset A) (rowMass : ℝ)
    (kernel message : A → ℝ) : ℝ :=
  dictionarySum dictionary kernel message + rowMass - ∑ y ∈ dictionary, kernel y

end FIDTreePruning
