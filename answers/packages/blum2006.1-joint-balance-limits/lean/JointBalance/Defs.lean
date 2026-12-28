module

public import Mathlib

@[expose] public section

namespace JointBalance

inductive Tree
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def height : Tree → ℕ
  | .leaf => 0
  | .fork a b => max (height a) (height b) + 1

def sumT (f : Tree → ℚ) : Tree → ℚ
  | .leaf => 0
  | .fork a b => f (.fork a b) + sumT f a + sumT f b

def eligible (t : Tree) : ℚ := if 4 ≤ leaves t then 1 else 0

def raw : Tree → ℚ
  | .leaf => 0
  | .fork a b =>
    let n := leaves a + leaves b
    let m := (n + 1) / 2
    if 4 ≤ n then ((max (leaves a) (leaves b) : ℕ) - (m : ℚ)) / ((n : ℚ) - 1 - m) else 0

def corr (n : ℕ) : ℚ := if n % 2 = 0 then ((n : ℚ) - 1) / n else 1

def wt : Tree → ℚ
  | .leaf => 0
  | .fork a b =>
    let n := leaves a + leaves b
    if 4 ≤ n then corr n * (if leaves a = leaves b then 2 else 1) else 0

def num (t : Tree) : ℚ := corr (leaves t) * raw t

def g1 (t : Tree) : ℚ := num t - eligible t / 2
def g2 (t : Tree) : ℚ := num t - wt t / 2
def bToll (t : Tree) : ℚ := (height t : ℚ)⁻¹

def totals (t : Tree) : Fin 3 → ℚ := ![sumT bToll t, sumT g1 t, sumT g2 t]

def smallCherry : Tree := .fork .leaf .leaf
def smallComb : Tree := .fork .leaf smallCherry
def smallBalanced : Tree := .fork smallCherry smallCherry

def fringes : Fin 4 → Tree :=
  ![.fork .leaf (.fork smallCherry smallBalanced),
    .fork .leaf (.fork smallComb smallComb),
    .fork smallCherry (.fork .leaf smallBalanced),
    .fork smallCherry (.fork smallCherry smallComb)]

def differences : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => totals (fringes i.succ) j - totals (fringes 0) j

def oddMoment (r : ℚ) : ℚ := (r + 1) / (12 * (r - 1))

def evenMoment (r : ℚ) : Fin 3 → ℚ :=
  ![(r ^ 2 - r + 1) / (12 * r * (r - 1)),
    (r + 1) * (2 * r - 1) / (24 * r * (r - 1)),
    (2 * r - 1) * (r ^ 2 + 4 * r - 3) / (24 * r ^ 2 * (r - 1))]

def pairedMoment (r : ℚ) (i : Fin 3) : ℚ :=
  8 * (evenMoment r i / ((2 * r) * (2 * r + 1)) +
    oddMoment r / ((2 * r + 1) * (2 * r + 2)))

def coeff (i : Fin 3) : Fin 5 → ℚ :=
  (![![-16/9, 2/9, 2/3, -1/3, 0],
     ![2/9, 2/9, -1/3, 1/6, 0],
     ![74/9, 2/9, -13/3, 13/6, -1/2]] : Fin 3 → Fin 5 → ℚ) i

end JointBalance
