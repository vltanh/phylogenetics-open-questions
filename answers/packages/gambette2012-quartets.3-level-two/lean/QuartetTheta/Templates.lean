module

public import Mathlib

@[expose] public section

namespace QuartetTheta

abbrev Layout := List Nat × List Nat × List Nat

abbrev Pairing := Nat × Nat × Nat × Nat

def matchings : List Nat → List Pairing
  | [a, b, c, d] => [(a, b, c, d), (a, c, b, d), (a, d, b, c)]
  | _ => []

def cells (n : Nat) : List (List Nat) :=
  (List.range n).sublistsLen 4

def allows (layout : Layout) (q : Pairing) : Bool :=
  let (a, b, c, d) := q
  let keep := fun i => i == a || i == b || i == c || i == d
  let x := layout.1.filter keep
  let y := layout.2.1.filter keep
  let z := layout.2.2.filter keep
  if !x.isEmpty && !y.isEmpty && !z.isEmpty then true
  else
    let cycle := if x.isEmpty then y ++ z.reverse
      else if y.isEmpty then x ++ z.reverse else x ++ y.reverse
    match cycle with
    | [p, q, r, s] =>
        !((a == p && b == r) || (a == r && b == p) ||
          (a == q && b == s) || (a == s && b == q))
    | _ => false

def anchors : Layout := ([0, 1], [2, 3], [4, 5])

def template : Layout := ([0, 6, 1], [2, 3], [4, 5])

def profile (n : Nat) (layout : Layout) : List Pairing :=
  ((cells n).flatMap matchings).filter (allows layout)

def candidateInsertions : List Layout :=
  let (a, b, c) := anchors
  let inserted := fun arm => (List.range 3).map fun i => arm.take i ++ [6] ++ arm.drop i
  (inserted a).map (fun x => (x, b, c)) ++
    (inserted b).map (fun y => (a, y, c)) ++
    (inserted c).map (fun z => (a, b, z))

theorem anchor_profile_multiplicities :
    ((cells 6).filter (fun cell => (matchings cell).all (allows anchors))).length = 12 ∧
      (cells 6).all (fun cell => 2 ≤ ((matchings cell).filter (allows anchors)).length) = true := by
  decide +kernel

theorem template_at_least_two :
    (cells 7).all (fun cell => 2 ≤ ((matchings cell).filter (allows template)).length) = true := by
  decide +kernel

theorem template_unique_insertion :
    (candidateInsertions.filter fun candidate => (profile 7 template).all (allows candidate)) =
      [template] := by
  decide +kernel

/-- The possible layouts after retaining only a pair of variables and the
anchors on the other two arms used by the separation constraint. -/
theorem variable_pair_constraint :
    allows ([6, 7], [2], [4]) (6, 2, 7, 4) = true ∧
      allows ([7, 6], [2], [4]) (6, 2, 7, 4) = true := by
  decide +kernel

end QuartetTheta
