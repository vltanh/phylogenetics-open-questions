import Mathlib

noncomputable section

open scoped BigOperators

namespace GenotypeLengths

abbrev Matrix := ℕ → ℕ → ℝ
abbrev Lengths := ℕ → ℝ

structure Join where
  left : ℕ
  right : ℕ
  parent : ℕ

def activeAfter (active : Finset ℕ) (p : Join) : Finset ℕ :=
  insert p.parent ((active.erase p.left).erase p.right)

def activeAt (n : ℕ) (h : List Join) : Finset ℕ :=
  h.foldl activeAfter (Finset.range n)

def rowSum (active : Finset ℕ) (d : Matrix) (i : ℕ) : ℝ :=
  ∑ k ∈ active, d i k

def q (active : Finset ℕ) (d : Matrix) (i j : ℕ) : ℝ :=
  ((active.card : ℝ) - 2) * d i j - rowSum active d i - rowSum active d j

def update (d : Matrix) (p : Join) : Matrix :=
  fun i j =>
    if i = j then 0
    else if i = p.parent then (d p.left j + d p.right j - d p.left p.right) / 2
    else if j = p.parent then (d p.left i + d p.right i - d p.left p.right) / 2
    else d i j

def limb (active : Finset ℕ) (d : Matrix) (p : Join) : ℝ :=
  (d p.left p.right +
      (rowSum active d p.left - rowSum active d p.right) /
        ((active.card : ℝ) - 2)) / 2

def forcedLengths : List Join → Finset ℕ → Matrix → Lengths
  | [], active, d => fun i =>
      rowSum active d i - (∑ j ∈ active, rowSum active d j) / 4
  | p :: tail, active, d => fun i =>
      if i = p.left then limb active d p
      else if i = p.right then d p.left p.right - limb active d p
      else forcedLengths tail (activeAfter active p) (update d p) i

def legal : List Join → Finset ℕ → ℕ → Prop
  | [], active, _ => active.card = 3
  | p :: tail, active, next =>
      4 ≤ active.card ∧ p.left ∈ active ∧ p.right ∈ active ∧ p.left < p.right ∧
      p.parent = next ∧ p.parent ∉ active ∧
      legal tail (activeAfter active p) (next + 1)

def earlier (i j : ℕ) (p : Join) : Prop :=
  i < p.left ∨ (i = p.left ∧ j < p.right)

def wins (active : Finset ℕ) (d : Matrix) (p : Join) : Prop :=
  ∀ i ∈ active, ∀ j ∈ active, i < j →
    q active d p.left p.right ≤ q active d i j ∧
      (earlier i j p → q active d p.left p.right < q active d i j)

def accepts : List Join → Finset ℕ → Matrix → Prop
  | [], _, _ => True
  | p :: tail, active, d =>
      wins active d p ∧ accepts tail (activeAfter active p) (update d p)

def validGenotype (n : ℕ) (d : Matrix) : Prop :=
  (∀ i < n, d i i = 0) ∧
  ∀ i < n, ∀ j < n, d i j = d j i ∧ (i ≠ j → 0 < d i j)

def clusterStep (leaves : ℕ → Finset ℕ) (p : Join) : ℕ → Finset ℕ :=
  fun k => if k = p.parent then leaves p.left ∪ leaves p.right else leaves k

def clade (n : ℕ) (h : List Join) : ℕ → Finset ℕ :=
  h.foldl clusterStep (fun k => if k < n then {k} else ∅)

def cut (left : Finset ℕ) : Matrix :=
  fun i j => if (i ∈ left ↔ j ∈ left) then 0 else 1

def pendant (c : ℕ → ℝ) : Matrix :=
  fun i j => if i = j then 0 else c i + c j

def lengthIds (n : ℕ) (h : List Join) : Finset ℕ := Finset.range (n + h.length)

def patristic (n : ℕ) (h : List Join) (w : Lengths) : Matrix :=
  fun i j => ∑ e ∈ lengthIds n h, w e * cut (clade n h e) i j

def residual (n : ℕ) (h : List Join) (d : Matrix) : Matrix :=
  d - patristic n h (forcedLengths h (Finset.range n) d)

def shifted (d : Matrix) (left : Finset ℕ) (offset : ℝ) : Matrix :=
  fun i j => d i j + offset * cut left i j

def inBox (lo hi : ℝ) (indices : Finset ℕ) (w : Lengths) : Prop :=
  ∀ e ∈ indices, lo ≤ w e ∧ w e ≤ hi

def eligibleOffsets (n : ℕ) (h : List Join) (d : Matrix)
    (e : ℕ) (lo hi : ℝ) : Set ℝ :=
  {offset |
    let candidate := shifted d (clade n h e) offset
    validGenotype n candidate ∧ accepts h (Finset.range n) candidate ∧
      inBox lo hi (lengthIds n h) (forcedLengths h (Finset.range n) candidate)}

abbrev Nucleotide := Fin 4

def intercept (a b : Nucleotide → ℝ) : ℝ :=
  (∑ i : Nucleotide, a i) * (∑ i : Nucleotide, b i) / 16

def slope (a b : Nucleotide → ℝ) : ℝ :=
  (∑ i : Nucleotide, a i * b i) / 4 - intercept a b

def jc (u : ℝ) (i j : Nucleotide) : ℝ :=
  (1 - u) / 4 + if i = j then u else 0

noncomputable def branchLikelihood {m : ℕ} (a b : Fin m → Nucleotide → ℝ)
    (counts : Fin m → ℕ) (u : ℝ) : ℝ :=
  ∑ k : Fin m, (counts k : ℝ) * Real.log (intercept (a k) (b k) + slope (a k) (b k) * u)

end GenotypeLengths
