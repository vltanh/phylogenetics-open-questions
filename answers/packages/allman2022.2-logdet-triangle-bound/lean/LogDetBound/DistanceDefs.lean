module

public import LogDetBound.ModeDefs

@[expose] public section
namespace LogDetBound

noncomputable section

/-- Scale-invariant restrictions on distances, in the order ab, ac, bc. -/
def cone (s : Shape) (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  match s with
  | .tree => c = b ∧ a < b
  | .triangle => c = b ∧ a < 2*b
  | .balanced => a < c ∧ b < c
  | .skew => b < a ∧ c < a ∧ a < b+c

def realized (s : Shape) (m : ℕ) (a b c : ℝ) : Prop :=
  witness s m (coordinate (m+2) a) (coordinate (m+2) b) (coordinate (m+2) c)

def normalized (s : Shape) (m : ℕ) (a b c : ℝ) : Prop :=
  a+b+c = 1 ∧ ∃ t : ℝ, 0 < t ∧ realized s m (t*a) (t*b) (t*c)

end

end LogDetBound
