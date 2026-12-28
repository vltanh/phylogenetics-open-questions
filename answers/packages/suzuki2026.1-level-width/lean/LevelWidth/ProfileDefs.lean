module

public import LevelWidth.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelWidth

/-- Expression for a reachable entry at a fixed support marking. -/
inductive CountTerm where
  | value : ℕ → CountTerm
  | join : CountTerm → CountTerm → CountTerm
  | choice : CountTerm → CountTerm → CountTerm

def CountTerm.exactCount : CountTerm → ℕ
  | .value n => n
  | .join x y => x.exactCount + y.exactCount
  | .choice x y => max x.exactCount y.exactCount

def CountTerm.depth : CountTerm → ℕ
  | .value _ => 0
  | .join x y | .choice x y => max x.depth y.depth + 1

def CountTerm.capped (k : ℕ) : CountTerm → ℕ
  | .value n => cap k n
  | .join x y => cap k (x.capped k + y.capped k)
  | .choice x y => max (x.capped k) (y.capped k)

noncomputable def CountTerm.rounded (r : ℝ → ℝ) : CountTerm → ℝ
  | .value n => n
  | .join x y => r (x.rounded r + y.rounded r)
  | .choice x y => r (max (x.rounded r) (y.rounded r))

end LevelWidth
