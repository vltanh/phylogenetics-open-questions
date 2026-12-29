import Mathlib

namespace QuintetIdeals

abbrev Observed := MvPolynomial (Fin 6) ℂ
abbrev Parameters := MvPolynomial (Fin 5) ℂ

-- The six observations remaining after the affine and graph eliminations.
noncomputable def a : Observed := MvPolynomial.X 0
noncomputable def b : Observed := MvPolynomial.X 1
noncomputable def c : Observed := MvPolynomial.X 2
noncomputable def d : Observed := MvPolynomial.X 3
noncomputable def f : Observed := MvPolynomial.X 4
noncomputable def k : Observed := MvPolynomial.X 5

noncomputable def s : Observed := b - 1
noncomputable def numeratorSmall : Observed := d - a
noncomputable def numeratorCubic : Observed := b * a - d
noncomputable def numeratorT : Observed := numeratorCubic + s * c
noncomputable def numeratorR : Observed := numeratorCubic + s * f

noncomputable def numerator0 : Observed := b * numeratorR ^ 3 - numeratorCubic * numeratorT ^ 2

noncomputable def numerator4 : Observed :=
  (3 * k * s + 2 * numeratorCubic) * numeratorT ^ 6 -
    3 * b * numeratorR ^ 3 * numeratorT ^ 4 -
    numeratorSmall * b ^ 3 * numeratorR ^ 6

noncomputable def numerator5 : Observed :=
  let P := d - b * a
  (a * s + P) * (k * s - P) ^ 3 - P * (f * s - P) ^ 3

-- Free effective parameter coordinates in the reduced maps.
noncomputable def pb : Parameters := MvPolynomial.X 0
noncomputable def py : Parameters := MvPolynomial.X 1
noncomputable def pt : Parameters := MvPolynomial.X 2
noncomputable def px : Parameters := MvPolynomial.X 3
noncomputable def pz : Parameters := MvPolynomial.X 4

noncomputable def reducedMap (coordinates : Fin 6 → Parameters) : Observed →+* Parameters :=
  MvPolynomial.eval₂Hom MvPolynomial.C coordinates

noncomputable def model0 : Observed →+* Parameters :=
  let n := pb * pt * px ^ 3
  let last := pz * px ^ 3 * pb * (pt + px ^ 3 * pb ^ 2 * py)
  reducedMap ![n + py, pb, pt - n, n + pb * py, pt * px - n, last]

noncomputable def model4 : Observed →+* Parameters :=
  let n := MvPolynomial.C ((1 : ℂ) / 5) * (3 * pt * pz * px ^ 3 * pb - 2 * py * px ^ 6 * pb ^ 3)
  let last := pb * pt * px ^ 3 - MvPolynomial.C ((2 : ℂ) / 3) * n +
    MvPolynomial.C ((1 : ℂ) / 3) * py * pb ^ 3 * px ^ 6
  reducedMap ![n + py, pb, pt - n, n + pb * py, pt * px - n, last]

noncomputable def model5 : Observed →+* Parameters :=
  let p := py * px ^ 6 * pb ^ 3
  reducedMap ![py - p, pb, pt + p, pb * py - p, pz + p, pb * px ^ 2 * pz + p]

noncomputable def isFullReducedIdeal (model : Observed →+* Parameters) (numerator : Observed) : Prop :=
  ∃ F : Observed, s * F = numerator ∧ ¬ (s ∣ F) ∧ Irreducible F ∧
    RingHom.ker model = Ideal.span {F}

end QuintetIdeals
