module

public import SweepTracts.SmallDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


/-- `prop:small` Flip rate of a parental equality indicator. -/
theorem pair_flip (a b : Bool) (f : Bool → ℝ) :
    (f (a == b) - f (!a == b))/2 + (f (a == b) - f (a == !b))/2 =
      f (a == b) - f (!(a == b)) := by
  cases a <;> cases b <;> simp

/-- `prop:small` Transition rates for the number of constant maps. -/
theorem count_flips (a b c : Bool) (f : Fin 4 → ℝ) :
    let k := pairCount a b c
    (f k - f (pairCount (!a) b c)) + (f k - f (pairCount a (!b) c)) +
      (f k - f (pairCount a b (!c))) =
    k.val * (f k - f (k-1)) + (3-k.val:ℝ) * (f k - f (k+1)) := by
  cases a <;> cases b <;> cases c <;> norm_num [pairCount] <;> ring

/-- `prop:small` Root class transitions induced by parental flips. -/
theorem root_flips (a b c : Bool) (f : Fin 3 → ℝ) :
    let r := rootClass a b c
    (f r - f (rootClass (!a) b c))/2 + (f r - f (rootClass a (!b) c))/2 +
      (f r - f (rootClass a b (!c)))/2 =
    (f r - f 0)/2 + (f r - f 1) + (f r - f 2)/2 := by
  cases a <;> cases b <;> cases c <;> simp [rootClass] <;> ring

/-- `prop:small` A binary parental map merges a distinct pair exactly when constant. -/
theorem binary_step (f : Bool → Bool) (a b : Bool) :
    f a = f b ↔ a = b ∨ f false = f true := by
  cases a <;> cases b <;> simp [eq_comm]

/-- `prop:small` Agreement in terms of the map counts and root class. -/
theorem projected_good (a b c x y z j : Bool) :
    smallGood (pairCount a b c,rootClass x y z,j) =
      (a || b || c || ((x == y) && (!(y == z) || j))) := by
  have hh (r : Fin 3) :
      smallGood (pairCount a b c,r,j) =
        (a || b || c || ((r == 0) || ((r == 2) && j))) := by
    cases a <;> cases b <;> cases c <;> norm_num [smallGood,pairCount]
  rw [hh]
  cases x <;> cases y <;> cases z <;> simp [rootClass]

end SweepTracts
