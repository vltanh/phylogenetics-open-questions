import Mathlib

namespace OpeningCuts

inductive Mark where
  | neutral
  | reset
  | hit
  deriving DecidableEq

def openings : Bool → List Mark → ℕ
  | _, [] => 0
  | paid, .neutral :: rest => openings paid rest
  | _, .reset :: rest => openings false rest
  | paid, .hit :: rest => (if paid then 0 else 1) + openings true rest

def noHitOnBothSidesOfReset (marks : List Mark) : Prop :=
  ¬ ∃ before left right after : List Mark,
    marks = before ++ [.hit] ++ left ++ [.reset] ++ right ++ [.hit] ++ after

def markOf (direction : Bool × Bool) (p : Bool × Bool) : Mark :=
  if p = (true,true) then .reset
  else if p = direction then .hit else .neutral

def edgeOpenings (direction : Bool × Bool) (pairs : List (Bool × Bool)) : ℕ :=
  openings false (pairs.map (markOf direction))

def arc (x y : Bool) (a : ℕ) : ℕ :=
  if x && !y then a else 0

def chain : Bool → List Bool → ℕ
  | _, [] => 0
  | old, new :: more => arc old new 1 + chain new more

def markResetBit (b : Bool) : Mark :=
  if b then .reset else .hit

def PositiveActivation (xs : List Bool) (z : Bool) : Prop :=
  ∀ x ∈ xs, x = true → z = true

def NegativeActivation (xs : List Bool) (z : Bool) : Prop :=
  ∀ x ∈ xs, z = true → x = true

def deletionOnly (pairs : List (Bool × Bool)) : Prop :=
  ∀ e ∈ pairs, e.2 = true → e.1 = true

def parentPresentChildBits (pairs : List (Bool × Bool)) : List Bool :=
  (pairs.filter Prod.fst).map Prod.snd

def deletionOpenings (parent child : List Bool) : ℕ :=
  edgeOpenings (true,false) (parent.zip child)

end OpeningCuts
namespace OpeningCutsChallenge
open OpeningCuts

theorem mismatch_length_arcs (parent child : Bool) (ins del : ℕ) :
    (if (parent,child) = (false,true) then ins else 0) +
      (if (parent,child) = (true,false) then del else 0) =
      arc child parent ins + arc parent child del := by
  sorry

theorem erase_always_neutral (paid : Bool) (marks : List Mark) :
    openings paid (marks.filter (fun m => decide (m ≠ Mark.neutral))) = openings paid marks := by
  sorry

theorem mandatory_anchor_splits (left right : List Mark) :
    openings false (left ++ [Mark.reset] ++ right) =
      openings false left + openings false right := by
  sorry

theorem projected_runs_are_cut_arcs (zs : List Bool) :
    openings false (zs.map markResetBit) = chain true zs := by
  sorry

theorem no_interior_reset_is_one_activation (marks : List Mark)
    (h : noHitOnBothSidesOfReset marks) :
    openings false marks = if Mark.hit ∈ marks then 1 else 0 := by
  sorry

theorem positive_OR_auxiliary (xs : List Bool) (weight : ℕ) :
    (∃ z, PositiveActivation xs z ∧
      arc z false weight = (if true ∈ xs then weight else 0)) ∧
    (∀ z, PositiveActivation xs z →
      (if true ∈ xs then weight else 0) ≤ arc z false weight) := by
  sorry

theorem negative_OR_auxiliary (xs : List Bool) (weight : ℕ) :
    (∃ z, NegativeActivation xs z ∧
      arc true z weight = (if false ∈ xs then weight else 0)) ∧
    (∀ z, NegativeActivation xs z →
      (if false ∈ xs then weight else 0) ≤ arc true z weight) := by
  sorry

theorem fixed_parent_projection (pairs : List (Bool × Bool)) (h : deletionOnly pairs) :
    edgeOpenings (true,false) pairs = chain true (parentPresentChildBits pairs) := by
  sorry

theorem fixed_child_absent_activation (parent : List Bool) :
    deletionOpenings parent (List.replicate parent.length false) =
      if true ∈ parent then 1 else 0 := by
  sorry

theorem opening_not_submodular :
    deletionOpenings [false,true] [false,true] = 0 ∧
    deletionOpenings [true,true] [false,false] = 1 ∧
    deletionOpenings [true,true] [false,true] = 1 ∧
    deletionOpenings [false,true] [false,false] = 1 := by
  sorry

end OpeningCutsChallenge
