module

public import TriangleRegions.FaceDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Barrier

abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def value (c : Coeff) (r : ℝ) := c.1+c.2.1*r+c.2.2.1*r^2+c.2.2.2*r^3

def coefficients (v : Ratio) (X Y Z : ℝ) : Face → Coeff
  | .hybrid .zeroH => (-2*v.b,v.u-v.a-3*v.b*v.u-v.b,2*v.u*(v.u-v.a-v.b),(1-v.a)*v.u^2)
  | .hybrid .oneH => (2*v.b,v.a+v.b-v.u,v.a*v.u,0)
  | .hybrid .zeroK => (1-v.b,2*(v.u-v.a-v.b),v.u-3*v.a*v.u-v.a-v.b,-2*v.a*v.u)
  | .hybrid .oneK => (v.b,v.a+v.b-v.u,2*v.a*v.u,0)
  | .stemX => (-X*v.b,v.u-X*(v.a+v.b),-X*v.a*v.u,0)
  | .stemY => (-Y,1-Y,0,0)
  | .stemZ => (1-Z,-Z*v.u,0,0)

def rank : Face → ℕ
  | .hybrid .zeroH | .hybrid .zeroK => 3
  | .hybrid .oneH | .hybrid .oneK | .stemX => 2
  | .stemY | .stemZ => 1

def det (n : ℕ) (c d : Coeff) : ℝ :=
  let a := c.1*d.2.1-c.2.1*d.1
  let b := c.1*d.2.2.1-c.2.2.1*d.1
  let e := c.1*d.2.2.2-c.2.2.2*d.1
  let f := e+c.2.1*d.2.2.1-c.2.2.1*d.2.1
  let g := c.2.1*d.2.2.2-c.2.2.2*d.2.1
  let h := c.2.2.1*d.2.2.2-c.2.2.2*d.2.2.1
  if n = 1 then a else if n = 2 then a*f-b^2
  else a*(f*h-g^2)-b*(b*h-e*g)+e*(b*g-e*f)

def equation (v : Ratio) (X Y Z : ℝ) (i j : Face) :=
  det (max (rank i) (rank j)) (coefficients v X Y Z i) (coefficients v X Y Z j)

def surface (d : Values) :=
  ∃ i j, i ≠ j ∧ equation d.ratios d.x d.y d.z i j = 0

def discriminant (d : Values) :=
  (d.ratios.u-d.x*(d.ratios.a+d.ratios.b))^2-4*d.x^2*d.ratios.a*d.ratios.u*d.ratios.b

end Barrier

end TriangleRegions
