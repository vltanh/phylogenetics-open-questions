module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace GridSampling
open scoped BigOperators
inductive Letter | A | B | C | D deriving DecidableEq, Repr
abbrev Col := Option Letter × Option Letter
abbrev Alignment := List Col
def valid (z : Alignment) (l r : List Letter) : Prop :=
  z.filterMap Prod.fst = l ∧ z.filterMap Prod.snd = r ∧ (none,none) ∉ z
def word (j : ℕ) (left : Bool) : List Letter :=
  let x := if left then Letter.A else Letter.B
  let y := if left then Letter.B else Letter.A
  (List.replicate j [x,y]).flatten ++ [x]
def ordinary (levels : List ℕ) : ℕ := (levels.map (fun j => 2*j+1)).sum
def delimiter (U : ℕ) : List Letter :=
  (List.replicate (U+1) (List.replicate U Letter.C ++ [Letter.D])).flatten
def row (levels : List ℕ) (left : Bool) : List Letter :=
  let g := delimiter (ordinary levels)
  g ++ (levels.map (fun j => word j left ++ g)).flatten
def guardTotal (levels : List ℕ) : ℕ := (levels.length+1)*(ordinary levels+1)^2
inductive Gap | aligned | left | right deriving DecidableEq
def kind : Col → Gap
  | (none, _) => .left
  | (_, none) => .right
  | _ => .aligned
def «matches» : Col → ℕ
  | (some a, some b) => if a=b then 1 else 0
  | _ => 0
def gapScore (x y : ℝ) (previous : Gap) : Alignment → ℝ
  | [] => 0
  | c :: cs =>
    let g := kind c
    (if g = .aligned then 0 else x + if previous = g then 0 else y) + gapScore x y g cs
def trimEndGaps (z : Alignment) : Alignment :=
  ((z.dropWhile (fun c => decide (kind c ≠ .aligned))).reverse.dropWhile
    (fun c => decide (kind c ≠ .aligned))).reverse
def value (z : Alignment) (x y : ℝ) (free : Bool) : ℝ :=
  ((z.map «matches»).sum : ℝ) - gapScore x y .aligned (if free then trimEndGaps z else z)
def envelope (levels : List ℕ) (x y : ℝ) : ℝ :=
  guardTotal levels + (levels.map fun (j : ℕ) => max 0 (2*((j:ℝ)-x-y))).sum
def Optimum (levels : List ℕ) (x y : ℝ) (free : Bool) (v : ℝ) : Prop :=
  (∃ z, valid z (row levels true) (row levels false) ∧ value z x y free = v) ∧
  ∀ z, valid z (row levels true) (row levels false) → value z x y free ≤ v
/-- Codes A, B, C, D denote Ala, Trp, Cys, Tyr respectively. -/
def pam : Letter → Letter → ℕ
  | .A, .A => 10
  | .A, .B | .B, .A => 2
  | .A, .C | .C, .A => 6
  | .A, .D | .D, .A => 5
  | .B, .B => 25
  | .B, .C | .C, .B => 0
  | .C, .C => 20
  | .D, .D => 18
  | _, _ => 8
def pamPair : Col → ℕ
  | (some a, some b) => pam a b
  | _ => 0
def pamWord (j : ℕ) (left : Bool) : List Letter :=
  let a := List.replicate (5*j) Letter.A
  let b := List.replicate j Letter.B
  if left then a ++ b else b ++ a
def pamWidth (levels : List ℕ) := 62*levels.sum
def pamRow (levels : List ℕ) (left : Bool) : List Letter :=
  let g := delimiter (pamWidth levels)
  g ++ (levels.map (fun j => pamWord j left ++ g)).flatten
def pamValue (z : Alignment) (x y : ℝ) (free : Bool) : ℝ :=
  ((z.map pamPair).sum : ℝ) - gapScore x y .aligned (if free then trimEndGaps z else z)
def pamEnvelope (levels : List ℕ) (x y : ℝ) : ℝ :=
  let U := pamWidth levels
  ((levels.length:ℝ)+1)*(U+1)*(20*U+18) +
  (levels.map fun (j : ℕ) => max (44*(j:ℝ)) (50*(j:ℝ)-2*j*x-2*y)).sum
def PamOptimum (levels : List ℕ) (x y : ℝ) (free : Bool) (v : ℝ) : Prop :=
  (∃ z, valid z (pamRow levels true) (pamRow levels false) ∧ pamValue z x y free = v) ∧
  ∀ z, valid z (pamRow levels true) (pamRow levels false) → pamValue z x y free ≤ v

/-- The shifted blocks at a strict parameter point in the experimental window. -/
def FanCell (S T : Finset ℕ) (x y : ℝ) : Prop :=
  0 < x ∧ x < 10 ∧ 0 < y ∧ y < 10 ∧
  (∀ j ∈ S, (j:ℝ)*(3-x) ≠ y) ∧ T = S.filter (fun j : ℕ => y < (j:ℝ)*(3-x))
def spread (n : ℕ) := (List.range (n+1)).map (fun i => 2*i+10)
def concentrated (n : ℕ) := List.replicate (n+1) (n+10)
abbrev Bits (M : ℕ) := Fin (M-1) → Bool
def bit {M} (z : Bits M) (i : ℕ) : Bool :=
  if i=0 ∨ i=M then true else if h : i-1 < M-1 then z ⟨i-1,h⟩ else false
def ones {M} (z : Bits M) : ℕ := (Finset.univ.filter (fun i => z i = true)).card
def strips {M} (z : Bits M) : ℕ := 1 + ones z
def misses {M} (z : Bits M) : ℕ :=
  ((Finset.range M).filter (fun i => bit z i = true ∧ bit z (i+1) = true)).card
def chance {M} (z : Bits M) (p : ℝ) : ℝ := p^(ones z) * (1-p)^(M-1-ones z)
def fullFraction {M} (z : Bits M) : ℝ := misses z / ((strips z + 2 : ℕ) : ℝ)
def transfer (p u v : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  ((state.1+state.2)*(1-p), u*p*(state.1+v*state.2))
def tooFar (M : ℕ) (p eps : ℝ) : ℝ := by
  classical
  exact ∑ z : Bits M, if eps ≤ |fullFraction z-p| then chance z p else 0
structure Halfplane where
  a : ℤ
  b : ℤ
  c : ℤ
  normal : a ≠ 0 ∨ b ≠ 0
def term (h : Halfplane) (x y : ℝ) : ℝ := h.a*x+h.b*y
def inside (rows : List Halfplane) (x y : ℝ) : Prop := ∀ h ∈ rows, term h x y < h.c
def closed (rows : List Halfplane) (x y : ℝ) : Prop := ∀ h ∈ rows, term h x y ≤ h.c
def bounded (rows : List Halfplane) : Prop :=
  ∃ R : ℝ, ∀ x y, closed rows x y → |x| ≤ R ∧ |y| ≤ R
end GridSampling
-- END SHARED DEFINITIONS
