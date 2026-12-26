module

public import Mathlib

@[expose] public section

namespace UniformPECR

/-- The number of unrooted binary resolutions after contracting k edges in one component. -/
def refinementCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 3) * refinementCount k

def commutingWeight (m r : ℕ) : ℕ := m.choose r * 2^r

def interactingWeight (m a r : ℕ) : ℕ :=
  if r < 2 then 0 else a * (m - 2).choose (r - 2) * refinementCount r

end UniformPECR
