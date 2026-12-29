module

public import FullTripletDP.ChainDefs

@[expose] public section

namespace FullTripletDP

/-- Upper tie break at the clipped quadratic vertex. -/
def pick (a q : ℕ) : ℕ := min q ((a + 2 * q + 1) / 4)

def intercept (a q : ℕ) : ℕ :=
  pick a q * (choose2 a + a * (q - pick a q))

def envelope (s d : ℕ) : ℕ :=
  (Finset.range (s + 1)).sup fun a => intercept a (s - a) + d * (a * (s - a))

noncomputable def row (s d : ℕ) : ℕ :=
  best d + d * choose2 s + envelope s d

end FullTripletDP
