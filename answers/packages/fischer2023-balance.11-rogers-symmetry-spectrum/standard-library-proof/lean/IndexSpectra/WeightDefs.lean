module

public import Std.Tactic

@[expose] public section

namespace IndexSpectra

/-- Number of one-bits in a natural number. -/
def weight (n : Nat) : Nat := if n = 0 then 0 else weight (n / 2) + n % 2
termination_by n
decreasing_by omega

end IndexSpectra
