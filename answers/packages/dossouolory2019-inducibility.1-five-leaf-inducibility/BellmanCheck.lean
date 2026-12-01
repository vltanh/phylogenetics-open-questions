module
public import Mathlib.Tactic
@[expose] public section
namespace FiveLeaf.Bellman

structure Point where
  pos : ℤ
  ordinate : ℤ
  deriving Inhabited

structure Data where
  d : ℤ
  v : ℤ
  pts : ℕ → Point

def Data.get (q : Data) (i : ℕ) := q.pts i

/-- The coefficients of the quartic slack on one destination interval,
before the basis change to the Bernstein basis. -/
def fine [LinearOrder K] [CommRing K] [IsStrictOrderedRing K] (d v z w h u a b : K) : Prop :=
  let t := 6*d+2*w-z
  let p := (z-w)*(6*d+w)
  let q := z-6*d-2*w
  let k := d^5
  let c0 := (u-a)*k-v*z*p*t^2
  let c1 := (a-b)*k-v*z*h*(q*t^2+4*p*t)
  let c2 := -v*z*h^2*(-t^2+4*q*t+4*p)
  let c3 := -v*z*h^3*(-4*t+4*q)
  let c4 := 4*v*z*h^4
  0≤c0 ∧ 0≤4*c0+c1 ∧ 0≤6*c0+3*c1+c2 ∧
    0≤4*c0+3*c1+2*c2+c3 ∧ 0≤c0+c1+c2+c3+c4

instance (d v z w h u a b : ℤ) : Decidable (fine d v z w h u a b) := by unfold fine;infer_instance

def row (q : Data) (i : ℕ) : Bool :=
  let pt := q.get i
  decide (q.v*pt.pos*(6*q.d+pt.pos)^4 ≤ 16*pt.ordinate*q.d^5) &&
  (List.range i).all fun j =>
    let left := q.get j
    let right := q.get (j+1)
    decide (fine q.d q.v pt.pos left.pos (right.pos-left.pos) pt.ordinate left.ordinate right.ordinate)

end FiveLeaf.Bellman
