module

public import FullTripletDP.LimitDefs

@[expose] public section

namespace FullTripletDP

noncomputable def homogeneous (a b c d : ℝ) : ℝ :=
  3 * (d * ((a + b + c)^2 + 2 * a * (b + c)) + c * (a^2 + 2 * a * b))

noncomputable def projected (p : ℝ) : ℝ := 3 * p * (2 - p)^2 / 8
noncomputable def slope (p : ℝ) : ℝ := 3 + 6 * p - 6 * p^2

noncomputable def gap (r p : ℝ) : ℝ :=
  12 * r * (r - projected p) - (slope p - 3 * r)^2

noncomputable def poly (p : ℝ) : ℝ :=
  18*p^6 + 210*p^5 + 731*p^4 - 1888*p^3 + 360*p^2 + 608*p - 208

noncomputable def den (p : ℝ) : ℝ := 3*p^2 + 8*p - 4

noncomputable def alpha (p : ℝ) : ℝ :=
  -8 * (2*p - 1) * (2*p^2 - 2*p - 1) / den p

def critical (p : ℝ) : Prop :=
  54243390671549121551 / 10^20 ≤ p ∧ p ≤ 54243390671549121552 / 10^20 ∧ poly p = 0

noncomputable def quotient (p r x : ℝ) : ℝ :=
  -108*p^2 - 9*p*r + 144*p - 18*r - 36*x^2 + x*(-72*p - 9*r/2 + 72)

noncomputable def sextic (z : ℝ) : ℝ :=
  59049*z^6 - 5095710*z^5 + 110524257*z^4 + 207716616*z^3 -
    212930640*z^2 - 6938112*z + 21413824

end FullTripletDP
