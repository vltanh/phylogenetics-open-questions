module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace AnchorCuts

open scoped BigOperators

abbrev PairIndex (n : ℕ) := Fin n × Fin n
abbrev Costs (n : ℕ) := PairIndex n → ℤ
abbrev Mask (n : ℕ) := Fin n → Bool
abbrev PairMask := Bool × Bool

def pairs (n : ℕ) : Finset (PairIndex n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def pairCharge (substitution openLeft openRight extendLeft extendRight : ℤ)
    (previous current : PairMask) : ℤ :=
  if current = (true, true) then substitution
  else if current = (true, false) then
    extendLeft + if previous = current then 0 else openLeft
  else if current = (false, true) then
    extendRight + if previous = current then 0 else openRight
  else 0

def pairPathCost (oLeft oRight eLeft eRight : ℤ) :
    PairMask → List (PairMask × ℤ) → ℤ
  | _, [] => 0
  | previous, (current, substitution) :: columns =>
      pairCharge substitution oLeft oRight eLeft eRight previous current +
        pairPathCost oLeft oRight eLeft eRight current columns

structure Column (n : ℕ) where
  active : Mask n
  substitution : Costs n

def pairMask {n : ℕ} (active : Mask n) (ij : PairIndex n) : PairMask :=
  (active ij.1, active ij.2)

def columnCost {n : ℕ} (opening extension : Costs n)
    (previous : Mask n) (column : Column n) : ℤ :=
  (pairs n).sum fun ij =>
    pairCharge (column.substitution ij) (opening ij) (opening (ij.2, ij.1))
      (extension ij) (extension (ij.2, ij.1))
      (pairMask previous ij) (pairMask column.active ij)

def pathCost {n : ℕ} (opening extension : Costs n) :
    Mask n → List (Column n) → ℤ
  | _, [] => 0
  | prev, c :: cs => columnCost opening extension prev c + pathCost opening extension c.active cs

abbrev Nontrivial {n : ℕ} {G : Type*} (group : Fin n → G) : Prop :=
  ∃ i j, group i ≠ group j

def partitionCost {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (rows : Finset (Fin n)) : ℤ :=
  (pairs n).sum fun ij =>
    if ij.1 ∈ rows ∧ ij.2 ∈ rows then
      if group ij.1 = group ij.2 then require ij else avoid ij
    else 0

def internalCost {n : ℕ} (w : Costs n) (rows : Finset (Fin n)) : ℤ :=
  (pairs n).sum fun ij => if ij.1 ∈ rows ∧ ij.2 ∈ rows then w ij else 0

def CutLower {n : ℕ} (avoid : Costs n) (lower : ℤ) : Prop :=
  ∀ group : Fin n → Bool, Nontrivial group →
    lower ≤ partitionCost avoid (fun _ => 0) group Finset.univ

def singletonAvoid (ij : PairIndex 4) : ℤ :=
  if ij.2.val = 3 then 1
  else if (ij.1.val = 0 ∧ ij.2.val = 1) ∨ (ij.1.val = 1 ∧ ij.2.val = 2) then 20
  else 0

def singletonRequire (ij : PairIndex 4) : ℤ :=
  if ij.1.val = 0 ∧ ij.2.val = 2 then 4 else 0

end AnchorCuts
