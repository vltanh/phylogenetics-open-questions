import EvenFive.StatementSizes

namespace EvenFive
open RTree

abbrev Row := ℕ → ℚ

def weight (k : ℕ) : ℚ := if k % 2 = 0 then 1/2 else 1

def mixed (k : ℕ) (p q : Row) : ℚ :=
  weight k * (p (k/2)*q ((k+1)/2) + p ((k+1)/2)*q (k/2))

def combine (p q : Row) : Row := fun k =>
  p k + q k + if 2 ≤ k then mixed k p q else 0

def singletonRow : Row := fun k => if k = 1 then 1 else 0

/-- Each coefficient counts leaf sets inducing the even pattern of that size. -/
def copies : RTree → Row
  | .leaf => singletonRow
  | .node l r => combine (copies l) (copies r)

def profile : ℕ → Row
  | 0 => fun _ => 0
  | 1 => singletonRow
  | n+2 => combine (profile ((n+2)/2)) (profile ((n+3)/2))
termination_by n => n
decreasing_by all_goals omega

def f (k n : ℕ) := profile n k

def h (k a b : ℕ) := mixed k (profile a) (profile b)

def OptimalSplit (k : ℕ) : Prop := ∀ a b : ℕ, combine (profile a) (profile b) k ≤ f k (a+b)

def load (k m : ℕ) : ℚ :=
  if k ≤ m then m * (1 - f k (m-1) / f k m) else k

def Ordered (k : ℕ) : Prop :=
  ∀ i j a b : ℕ, 1 ≤ i → i ≤ j → j ≤ k → a ≤ b → f i a * f j b ≥ f j a * f i b

def Through (K : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ K → OptimalSplit k

def DeleteBound (k n : ℕ) :=
  ((n : ℚ)-k)*f k n ≤ n*f k (n-1)

def Twice (k n t : ℕ) :=
  (2 : ℚ)^k * (f k n + f k t) ≤ 2*f k (n+t)

def rate (i x : ℕ) : ℚ :=
  if (i=3 ∧ 6 ≤ x) ∨ i=4 then 1/2 else 1/(i:ℚ)

end EvenFive
