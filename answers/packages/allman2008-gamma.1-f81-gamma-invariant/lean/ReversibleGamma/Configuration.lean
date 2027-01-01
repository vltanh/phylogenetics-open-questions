module

public import ReversibleGamma.Spectra

@[expose] public noncomputable section

namespace ReversibleGamma

/-- With two distance levels on a resolved quartet, some tied cherry has the short
distance. The longer opposite pendant then satisfies the bounds used in Fork. -/
theorem tied_cherry {a b c d e s l : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (he : 0 < e) (hs : 0 < s) (hl : s < l)
    (ab : a+b = s ∨ a+b = l) (cd : c+d = s ∨ c+d = l)
    (ac : a+c+e = s ∨ a+c+e = l) (ad : a+d+e = s ∨ a+d+e = l)
    (bc : b+c+e = s ∨ b+c+e = l) (bd : b+d+e = s ∨ b+d+e = l) :
    (c = d ∧ c+d = s ∧ d ≤ b ∧ b ≤ e+d ∧ b+e+d = l) ∨
    (a = b ∧ a+b = s ∧ b ≤ d ∧ d ≤ e+b ∧ d+e+b = l) := by
  sorry

end ReversibleGamma
