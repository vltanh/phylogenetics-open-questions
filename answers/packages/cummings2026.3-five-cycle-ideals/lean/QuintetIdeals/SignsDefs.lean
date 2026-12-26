module

public import QuintetIdeals.Defs

@[expose] public noncomputable section

namespace QuintetIdeals

/-- Primitive hypersurfaces in the common real chart, evaluated with N=sm, T=st,
R=sv, Y=sy. The stochastic chart has s=b−1<0. -/
def residuals (s b t v y m K : ℝ) : ℝ × ℝ × ℝ :=
  let N := s*m
  let T := s*t
  let R := s*v
  let Y := s*y
  ((b*R^3 - N*T^2)/s, ((K*s+2*N)*T^6 - 3*b*R^3*T^4 - Y*b^3*R^6)/s,
    (Y*N^3 - (K*s-N)*R^3)/s)

end QuintetIdeals
