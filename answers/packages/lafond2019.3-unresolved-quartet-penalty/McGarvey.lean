module
public import RankBase

@[expose] public section
namespace QuartetPenalty
open Finset
variable {X : Type*} [DecidableEq X]

/-- Two strict orders put a before b. Every comparison outside that directed
pair is reversed between the orders. The natural code supplies the tail order. -/
def front (id:X→ℕ) (a b x:X) : ℤ := if x=a then -2 else if x=b then -1 else id x

def rear (id:X→ℕ) (a b x:X) : ℤ := if x=a then -2 else if x=b then -1 else -(id x:ℤ)-4

theorem front_strict (id:X→ℕ) (hi:Function.Injective id) (a b:X) : Function.Injective (front id a b) := by
  intro x y eq
  unfold front at eq
  split_ifs at eq <;> first | (exfalso;omega) | (apply hi;omega) | grind

theorem rear_strict (id:X→ℕ) (hi:Function.Injective id) (a b:X) : Function.Injective (rear id a b) := by
  intro x y eq
  unfold rear at eq
  split_ifs at eq <;> first | (exfalso;omega) | (apply hi;omega) | grind

def sign (order:X→ℤ) (x y:X) : ℤ := if order x<order y then 1 else -1

theorem gadget_margin (id:X→ℕ) (hi:Function.Injective id) (a b x y:X) (ab:a≠b) (xy:x≠y) :
    sign (front id a b) x y + sign (rear id a b) x y =
      if x=a ∧ y=b then 2 else if x=b ∧ y=a then -2 else 0 := by
  have ne := hi.ne xy
  by_cases xa:x=a <;> by_cases xb:x=b <;> by_cases ya:y=a <;> by_cases yb:y=b <;>
    simp_all [sign,front,rear] <;> split_ifs <;> omega

/-- A directed arc with absolute integer multiplicity contributes that
many identical two-ballot gadgets. Its orientation is chosen separately. -/
theorem total_gadget_margin {I:Type*} [Fintype I] (id:X→ℕ) (hi:Function.Injective id)
    (a b:I→X) (weights:I→ℕ) (ab:∀i,a i≠b i) (x y:X) (xy:x≠y) :
    ∑i,(weights i:ℤ)*(sign (front id (a i) (b i)) x y+sign (rear id (a i) (b i)) x y) =
      2*∑i,(weights i:ℤ)*(if x=a i ∧ y=b i then 1 else if x=b i ∧ y=a i then -1 else 0) := by
  rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [gadget_margin id hi _ _ x y (ab i) xy]
  split_ifs <;> ring

end QuartetPenalty
