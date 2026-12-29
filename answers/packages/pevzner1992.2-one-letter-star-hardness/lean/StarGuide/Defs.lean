module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace StarGuide

open scoped BigOperators

abbrev Vertex (t r : ℕ) := Fin t × Fin r
abbrev Node (t r : ℕ) := Option (Vertex t r)
abbrev Symbol (t r : ℕ) := Option (Node t r)
abbrev Guide (t r : ℕ) := Equiv.Perm (Node t r)

structure Graph (t r : ℕ) where
  adj : Vertex t r → Vertex t r → Bool
  symmetric : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

def missing {t r : ℕ} (G : Graph t r) : Node t r → Node t r → ℤ
  | some x, some y => if x ≠ y ∧ G.adj x y = false then 1 else 0
  | _, _ => 0

def hubIndicator {t r : ℕ} (x : Node t r) : ℤ := if x = none then 1 else 0

def letterDistance {t r : ℕ} (D : ℤ) (G : Graph t r) (x y : Node t r) : ℤ :=
  if x = y then 0 else
    D + (if x = none ∨ y = none then 0 else 1) + missing G x y

def symbolDistance {t r : ℕ} (D : ℤ) (G : Graph t r) : Symbol t r → Symbol t r → ℤ
  | none, none => 0
  | none, some _ => D
  | some _, none => D
  | some x, some y => letterDistance D G x y

def IsMetricScoring {t r : ℕ} (d : Symbol t r → Symbol t r → ℤ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y, x ≠ y → 0 < d x y) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

def singleWord {t r : ℕ} (x : Node t r) : List (Node t r) := [x]

structure Alignment (t r : ℕ) where
  width : ℕ
  column : Node t r → Fin width

def cell {t r : ℕ} (a : Alignment t r) (x : Node t r) (j : Fin a.width) : Symbol t r :=
  if a.column x = j then some x else none

def columnPairScore {t r : ℕ} (D : ℤ) (G : Graph t r) (a : Alignment t r)
    (x y : Node t r) : ℤ :=
  ∑ j : Fin a.width, symbolDistance D G (cell a x j) (cell a y j)

def pairScore {t r : ℕ} (D : ℤ) (G : Graph t r) (a : Alignment t r)
    (x y : Node t r) : ℤ :=
  if a.column x = a.column y then letterDistance D G x y else 2 * D

def oneColumn (t r : ℕ) : Alignment t r where
  width := 1
  column := fun _ => 0

def leafCount (t r : ℕ) : ℤ := (t : ℤ) * (r : ℤ)
def communicationWeight (t r : ℕ) : ℤ := leafCount t r - (r : ℤ) + 1
def leafPairCount (t r : ℕ) : ℤ := leafCount t r * ((r : ℤ) - 1)

def spokeSum {t r : ℕ} (p : Guide t r) (w : Node t r → Node t r → ℤ) : ℤ :=
  ∑ v : Vertex t r, w (p none) (p (some v))

def withinSum {t r : ℕ} (p : Guide t r) (w : Node t r → Node t r → ℤ) : ℤ :=
  ∑ b : Fin t, ∑ i : Fin r, ∑ j : Fin r,
    if i = j then 0 else w (p (some (b, i))) (p (some (b, j)))

def guideScore {t r : ℕ} (p : Guide t r) (w : Node t r → Node t r → ℤ) : ℤ :=
  2 * communicationWeight t r * spokeSum p w + withinSum p w

def alignmentScore {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (a : Alignment t r) : ℤ := guideScore p (pairScore D G a)

def canonicalScore {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r) : ℤ :=
  guideScore p (letterDistance D G)

def hubGuide {t r : ℕ} (s : Equiv.Perm (Vertex t r)) : Guide t r := Equiv.optionCongr s

def badCount {t r : ℕ} (G : Graph t r) (p : Guide t r) : ℤ := withinSum p (missing G)

def baseline (D : ℤ) (t r : ℕ) : ℤ :=
  2 * communicationWeight t r * leafCount t r * D + (D + 1) * leafPairCount t r

def IsCliquePartition {t r : ℕ} (G : Graph t r) (s : Equiv.Perm (Vertex t r)) : Prop :=
  ∀ b : Fin t, ∀ i j : Fin r, i ≠ j → G.adj (s (b, i)) (s (b, j)) = true

def HasCliqueFactor {t r : ℕ} (G : Graph t r) : Prop :=
  ∃ s : Equiv.Perm (Vertex t r), IsCliquePartition G s

def Optimal {t r : ℕ} (D : ℤ) (G : Graph t r) (p : Guide t r)
    (a : Alignment t r) : Prop :=
  ∀ q : Guide t r, ∀ b : Alignment t r, alignmentScore D G p a ≤ alignmentScore D G q b

end StarGuide
