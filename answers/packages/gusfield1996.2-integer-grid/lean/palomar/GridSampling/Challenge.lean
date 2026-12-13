module
public import Mathlib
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
  guardTotal levels + (levels.map fun j => max 0 (2*((j:ℝ)-x-y))).sum
def Optimum (levels : List ℕ) (x y : ℝ) (free : Bool) (v : ℝ) : Prop :=
  (∃ z, valid z (row levels true) (row levels false) ∧ value z x y free = v) ∧
  ∀ z, valid z (row levels true) (row levels false) → value z x y free ≤ v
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

namespace GridSamplingChallenge
open GridSampling
open scoped BigOperators

theorem strict_grid (a b c x y h : ℤ) (hh : 0 < h) :
    (a:ℝ)*((x:ℝ)/h)+(b:ℝ)*((y:ℝ)/h)<c ↔ a*x+b*y ≤ h*c-1 := by sorry

theorem marker_index (U i j : ℕ) (forward : i*(U+1) ≤ j*(U+1)+U)
    (backward : j*(U+1) ≤ i*(U+1)+U) : i=j := by sorry

theorem delimiter_length (U : ℕ) : (delimiter U).length=(U+1)^2 := by sorry

theorem alternating_length (j : ℕ) (side : Bool) : (word j side).length=2*j+1 := by sorry

theorem synchronized_envelope (levels : List ℕ) (pos : ∀ j ∈ levels, 0<j)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (free : Bool) :
    Optimum levels x y free (envelope levels x y) := by sorry

theorem integral_strip (a b L : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ L) :
    (∃ x y : ℕ, 0<x ∧ x<L ∧ 0<y ∧ y<L ∧ a<x+y ∧ x+y<b) ↔ a+1<b := by sorry

theorem counts_from_gaps (M : ℕ) (hM : 2 ≤ M) (z : Bits M) :
    let selected := ((List.range (M+1)).filter (fun i => bit z i)).map (·+3)
    let gaps := selected.zip selected.tail
    gaps.length = strips z ∧
      (gaps.filter (fun ab => decide (ab.1+1=ab.2))).length = misses z := by sorry

theorem exact_pg_function (M : ℕ) (hM : 2 ≤ M) (p u v : ℝ) :
    (∑ z : Bits M, chance z p * u^(strips z) * v^(misses z)) =
      let s := (transfer p u v)^[M-1] (0,u)
      s.1+v*s.2 := by sorry

theorem first_moments (M : ℕ) (hM : 2 ≤ M) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ z : Bits M, chance z p * strips z) = 1+(M-1:ℝ)*p ∧
    (∑ z : Bits M, chance z p * misses z) = 2*p+(M-2:ℝ)*p^2 := by sorry

theorem exponential_miss_fraction (p eps : ℝ) (hp : 0<p) (hp1 : p≤1) (he : 0<eps) :
    ∃ A b : ℝ, 0<A ∧ 0<b ∧ ∀ M : ℕ, 2≤M → tooFar M p eps ≤ A*Real.exp (-b*M) := by sorry

theorem rounded_slack (B h Q error : ℝ) (hB : 0 ≤ B) (hq : 0 < Q) (hh : B*Q<h)
    (herr : error ≤ B/h) : error < 1/Q := by sorry

theorem universal_mesh (rows : List Halfplane) (B : ℕ) (hB : 1≤B)
    (normals : ∀ r ∈ rows, r.a.natAbs ≤ B ∧ r.b.natAbs ≤ B)
    (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    (∃ q : ℕ, 0<q ∧ q≤6*B^2 ∧ ∃ u v : ℤ, inside rows ((u:ℝ)/q) ((v:ℝ)/q)) ∧
    (∀ h : ℕ, 6*B^3<h → ∃ u v : ℤ, inside rows ((u:ℝ)/h) ((v:ℝ)/h)) := by sorry

end GridSamplingChallenge
