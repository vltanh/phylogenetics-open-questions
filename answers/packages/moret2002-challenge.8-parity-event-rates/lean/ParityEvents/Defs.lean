import Mathlib

namespace ParityEvents

noncomputable section

open scoped BigOperators

abbrev Signed := ℕ × Bool
abbrev Bits := Bool × Bool
abbrev Rates := Fin 3 → ℝ

def OddBit (k : ℕ) : Bool := k % 2 == 1

def ReverseSigned (w : List Signed) : List Signed :=
  w.reverse.map (fun x => (x.1, !x.2))

def InversionCount : List Signed → ℕ
  | [] => 0
  | h :: t => (t.filter (fun x => decide (x.1 < h.1))).length + InversionCount t

def Observe (w : List Signed) : Bits :=
  (OddBit (w.filter (fun x => !x.2)).length, OddBit (InversionCount w))

def BitDifference (a b : Bits) : Bits := (a.1 != b.1, a.2 != b.2)

def Character (j : Fin 3) (b : Bits) : Bool :=
  if j.val = 0 then b.1 else if j.val = 1 then b.2 else b.1 != b.2

def ReverseBit (s : ℕ) : Bool := OddBit (s.choose 2)

inductive Event where
  | inversion : (i j : ℕ) → Event
  | transposition : (i j k : ℕ) → Event
  | inverted : (i j k : ℕ) → (arc : Fin 3) → Event

def Valid (m : ℕ) : Event → Prop
  | .inversion i j => i < j ∧ j ≤ m
  | .transposition i j k => i < j ∧ j < k ∧ k ≤ m
  | .inverted i j k _ => i < j ∧ j < k ∧ k ≤ m

def Part (w : List Signed) (i j : ℕ) : List Signed := (w.drop i).take (j-i)

def Apply (w : List Signed) : Event → List Signed
  | .inversion i j => w.take i ++ ReverseSigned (Part w i j) ++ w.drop j
  | .transposition i j k => w.take i ++ Part w j k ++ Part w i j ++ w.drop k
  | .inverted i j k arc =>
    let a := Part w i j
    let b := Part w j k
    let mid := if arc.val = 0 then b ++ ReverseSigned a
      else if arc.val = 1 then ReverseSigned b ++ a
      else ReverseSigned a ++ ReverseSigned b
    w.take i ++ mid ++ w.drop k

def FlipVector : Event → Bits
  | .inversion i j => (OddBit (j-i), ReverseBit (j-i))
  | .transposition i j k => (false, OddBit ((j-i)*(k-j)))
  | .inverted i j k arc =>
    let a := j-i
    let b := k-j
    let swapParity := OddBit (a*b)
    if arc.val = 0 then (OddBit a, swapParity != ReverseBit a)
    else if arc.val = 1 then (OddBit b, swapParity != ReverseBit b)
    else (OddBit (a+b), ReverseBit a != ReverseBit b)

def Pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m+1)).flatMap fun i =>
    ((List.range (m+1)).filter fun j => decide (i < j)).map (fun j => (i,j))

def Triples (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (Pairs m).flatMap fun p =>
    ((List.range (m+1)).filter fun k => decide (p.2 < k)).map (fun k => (p.1,p.2,k))

def Events (m : ℕ) (k : Fin 3) : List Event :=
  if k.val = 0 then (Pairs m).map (fun p => .inversion p.1 p.2)
  else if k.val = 1 then (Triples m).map (fun p => .transposition p.1 p.2.1 p.2.2)
  else (Triples m).flatMap fun p =>
    List.ofFn fun arc : Fin 3 => .inverted p.1 p.2.1 p.2.2 arc

def MatrixP (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := fun j k =>
  let moves := Events m k
  ((moves.filter (fun e => Character j (FlipVector e))).length : ℝ) /
    (moves.length : ℝ)

def RowGap (m : ℕ) (k : Fin 3) : ℝ := MatrixP m 2 k - MatrixP m 1 k

def EdgeLengths (m : ℕ) (theta : Rates) : Rates := (MatrixP m).mulVec theta

noncomputable def PoissonMultiplier (theta p : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-theta) * (theta ^ k / (k.factorial : ℝ)) * (1-2*p)^k

noncomputable def PathCorrelation (m : ℕ) (j : Fin 3) (path : List Rates) : ℝ :=
  (path.map (fun theta =>
    ∏ k : Fin 3, PoissonMultiplier (theta k) (MatrixP m j k))).prod

noncomputable def Recover (m : ℕ) (len : Rates) : Rates :=
  let sumIX := len 0 / MatrixP m 0 0
  let inv := (len 2 - len 1 - RowGap m 2 * sumIX) / (RowGap m 0 - RowGap m 2)
  let inverted := sumIX - inv
  ![inv, (len 1 - MatrixP m 1 0 * inv - MatrixP m 1 2 * inverted) / MatrixP m 1 1,
    inverted]

end

end ParityEvents
