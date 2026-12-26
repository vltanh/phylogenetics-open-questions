module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter

noncomputable section

namespace QuartetSampling

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

abbrev State := Fin 4
abbrev Shape := Fin 3
abbrev Arm := Fin 5
abbrev Pattern := Fin 4 → State
abbrev Alignment (k : ℕ) := Fin k → Pattern
abbrev History (r : ℕ) := (i : Fin r) → Fin (2 * i.val + 5)
abbrev EdgeId (r : ℕ) := Fin (2 * r + 5)
abbrev Vertex (r : ℕ) := Fin (2 * r + 6)

structure Edge where
  parent : ℕ
  child : ℕ
  arm : Option Arm

def firstSide (shape : Shape) (i : Fin 4) : Bool :=
  i.val == 0 || i.val == shape.val + 1

def firstEdges (shape : Shape) : List Edge :=
  (List.ofFn fun i : Fin 4 =>
    ⟨if firstSide shape i then 4 else 5, i.val, some ⟨i.val, by omega⟩⟩)
    ++ [⟨4, 5, some 4⟩]

def insertLeaf (es : List Edge) (e : ℕ) : List Edge :=
  match es[e]? with
  | none => es
  | some old =>
    let leaf := es.length + 1
    let v := es.length + 2
    es.set e ⟨old.parent, v, old.arm⟩ ++ [⟨v, old.child, old.arm⟩, ⟨v, leaf, none⟩]

/-- Every element of the finite history type makes one uniform edge choice per insertion. -/
def edges {r : ℕ} (shape : Shape) (h : History r) : List Edge :=
  (List.ofFn fun i => (h i).val).foldl insertLeaf (firstEdges shape)

def edgeAt {r : ℕ} (shape : Shape) (h : History r) (e : EdgeId r) : Edge :=
  ((edges shape h)[e.val]?).getD ⟨0, 0, none⟩

def count {r : ℕ} (shape : Shape) (h : History r) (a : Arm) : ℕ :=
  ((edges shape h).filter fun e => e.arm == some a).length

def countMass {r : ℕ} (shape : Shape) (m : Arm → ℕ) : ℝ :=
  ((Finset.univ.filter fun h : History r => count shape h = m).card : ℝ) /
    (Fintype.card (History r) : ℝ)

def totalMass : ℕ → ℕ → ℝ
  | 0, s => if s = 5 then 1 else 0
  | r + 1, s =>
    totalMass r s * (1 - (s : ℝ) / (2 * r + 5 : ℕ)) +
    totalMass r (s - 1) * (((s - 1 : ℕ) : ℝ) / (2 * r + 5 : ℕ))

def jc (length : ℝ) (x y : State) : ℝ :=
  let q := Real.exp (-(4 / 3 : ℝ) * length)
  (if x = y then q else 0) + (1 - q) / 4

def readState {r : ℕ} (assignment : Vertex r → State) (v : ℕ) : State :=
  if h : v < 2 * r + 6 then assignment ⟨v, h⟩ else 0

def fullMarginal {r : ℕ} (shape : Shape) (h : History r)
    (length : EdgeId r → ℝ) (p : Pattern) : ℝ :=
  ∑ x : Vertex r → State,
    if ∀ i : Fin 4, readState (r := r) x i.val = p i then
      (1 / 4 : ℝ) * ∏ e : EdgeId r,
        let edge := edgeAt shape h e
        jc (length e) (readState (r := r) x edge.parent) (readState (r := r) x edge.child)
    else 0

def inducedLengths {r : ℕ} (shape : Shape) (h : History r)
    (length : EdgeId r → ℝ) (a : Arm) : ℝ :=
  ∑ e : EdgeId r, if (edgeAt shape h e).arm = some a then length e else 0

def quartetMass (shape : Shape) (length : Arm → ℝ) (p : Pattern) : ℝ :=
  ∑ x : State, ∑ y : State,
    (1 / 4 : ℝ) * jc (length 4) x y * ∏ i : Fin 4,
      jc (length ⟨i.val, by omega⟩) (if firstSide shape i then x else y) (p i)

def rising (s q : ℕ) : ℝ :=
  ∏ i : Fin q, ((s + i.val : ℕ) : ℝ)

def subtreeSize {r : ℕ} (shape : Shape) (h : History r) : ℕ :=
  ∑ j, count shape h j

def jointCountProbability (r : ℕ) (shape : Shape) (x : ℝ) (lower : Arm → ℝ) : ℝ :=
  ((Finset.univ.filter fun h : History r =>
    let s := subtreeSize shape h
    (s : ℝ) / Real.sqrt (2 * ((r + 4 : ℕ) : ℝ)) ≤ x ∧
      ∀ j, lower j ≤ (count shape h j : ℝ) / (s : ℝ)).card : ℝ) /
    (Fintype.card (History r) : ℝ)

def chiSixCDF (x : ℝ) : ℝ :=
  if x < 0 then 0
  else 1 - Real.exp (-(x^2 / 2)) * (1 + x^2 / 2 + x^4 / 8)

def totalCDF (r : ℕ) (x : ℝ) : ℝ :=
  ∑ s : Fin (2 * r + 6), if (s.val : ℝ) / Real.sqrt (2 * ((r + 4 : ℕ) : ℝ)) ≤ x
    then totalMass r s.val else 0

structure EdgeLaw (m : ℕ) where
  atom : Fin m → ℝ
  weight : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : (∑ i, weight i) = 1

def EdgeLaw.mean {m : ℕ} (law : EdgeLaw m) : ℝ := ∑ i, law.weight i * law.atom i

def lengthDeviation (r : ℕ) {m : ℕ} (law : EdgeLaw m) (shape : Shape) (epsilon : ℝ) : ℝ :=
  (∑ h : History r, ∑ w : EdgeId r → Fin m,
    if ∃ j, epsilon * Real.sqrt (2 * ((r + 4 : ℕ) : ℝ)) ≤
      |inducedLengths shape h (fun e => law.atom (w e)) j -
        law.mean * (count shape h j : ℝ)|
    then ∏ e, law.weight (w e) else 0) / (Fintype.card (History r) : ℝ)

def Bounded {m : ℕ} (law : EdgeLaw m) (a b : ℝ) : Prop :=
  ∀ i, a ≤ law.atom i ∧ law.atom i ≤ b

abbrev Rule (k : ℕ) := Alignment k → Shape → ℝ

def IsRule {k : ℕ} (rule : Rule k) : Prop :=
  (∀ A q, 0 ≤ rule A q) ∧ ∀ A, (∑ q, rule A q) = 1

def localCorrect {k : ℕ} (q : Shape) (L : Arm → ℝ) (rule : Rule k) : ℝ :=
  ∑ A : Alignment k, (∏ t, quartetMass q L (A t)) * rule A q

def averageSuccess {m r k : ℕ} (law : EdgeLaw m) (rule : Rule k) : ℝ :=
  (∑ q : Shape, ∑ h : History r, ∑ w : EdgeId r → Fin m,
    (∏ e, law.weight (w e)) *
      localCorrect q (inducedLengths q h fun e => law.atom (w e)) rule) /
    (3 * (Fintype.card (History r) : ℝ))

def empiricalCorrelation {k : ℕ} (A : Alignment k) (i j : Fin 4) : ℝ :=
  1 - (4 / 3 : ℝ) * ((Finset.univ.filter fun t => A t i ≠ A t j).card : ℝ) / (k : ℝ)

def fourPointSum {k : ℕ} (A : Alignment k) (q : Shape) : ℝ :=
  let d := fun i j => -(3 / 4 : ℝ) * Real.log (empiricalCorrelation A i j)
  if q = 0 then d 0 1 + d 2 3 else
  if q = 1 then d 0 2 + d 1 3 else d 0 3 + d 1 2

def fourPointChoice {k : ℕ} (A : Alignment k) : Shape :=
  if ∀ i j, i < j → 0 < empiricalCorrelation A i j then
    if h : ∃ q, ∀ q', q' ≠ q → fourPointSum A q < fourPointSum A q'
    then Classical.choose h else 0
  else 0

def fourPoint {k : ℕ} : Rule k := fun A q => if q = fourPointChoice A then 1 else 0

def sqrtTaxa (r : ℕ) : ℝ := Real.sqrt ((r + 4 : ℕ) : ℝ)

end QuartetSampling
