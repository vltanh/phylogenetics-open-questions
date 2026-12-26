module
public import Mathlib

/-! The published balanced-quartet conditional first-moment model of
Tabatabaee--Zhang--Warnow--Mirarab (2023), in survival coordinates. -/
namespace BalancedMoments

@[expose] public noncomputable section

@[ext] structure Parameters where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  la : ℝ
  lb : ℝ
  lc : ℝ
  ld : ℝ

def Valid (p : Parameters) : Prop :=
  0 < p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y < 1 ∧
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧
  0 < p.la ∧ 0 < p.lb ∧ 0 < p.lc ∧ 0 < p.ld

def H (x : ℝ) : ℝ := x - 1 - Real.log x
def survival (p : Parameters) : ℝ := p.x * p.y
def denominator (p : Parameters) : ℝ := 3 - 2 * survival p
def leftLength (p : Parameters) : ℝ := -Real.log p.x * p.a
def rightLength (p : Parameters) : ℝ := -Real.log p.y * p.b
def internalLength (p : Parameters) : ℝ := leftLength p + rightLength p
def nonmatchA (p : Parameters) : ℝ := p.la + leftLength p + 2 * p.c / 3
def nonmatchB (p : Parameters) : ℝ := p.lb + leftLength p + 2 * p.c / 3
def nonmatchC (p : Parameters) : ℝ := p.lc + rightLength p + 2 * p.c / 3
def nonmatchD (p : Parameters) : ℝ := p.ld + rightLength p + 2 * p.c / 3
def deltaA (p : Parameters) : ℝ :=
  (-3 * p.a * H p.x + p.c * (3 * p.x - survival p - 2)) / denominator p
def deltaC (p : Parameters) : ℝ :=
  (-3 * p.b * H p.y + p.c * (3 * p.y - survival p - 2)) / denominator p
def deltaI (p : Parameters) : ℝ :=
  (3 * p.a * H p.x + 3 * p.b * H p.y +
    3 * p.c * (survival p - p.x - p.y + 1)) / denominator p

@[ext] structure Means where
  ni : ℝ
  mi : ℝ
  na : ℝ
  ma : ℝ
  nb : ℝ
  mb : ℝ
  nc : ℝ
  mc : ℝ
  nd : ℝ
  md : ℝ

def means (p : Parameters) : Means where
  ni := p.c
  mi := p.c + deltaI p
  na := nonmatchA p
  ma := nonmatchA p + deltaA p
  nb := nonmatchB p
  mb := nonmatchB p + deltaA p
  nc := nonmatchC p
  mc := nonmatchC p + deltaC p
  nd := nonmatchD p
  md := nonmatchD p + deltaC p

def recoveredRatio (m : Means) : ℝ :=
  (m.mi - m.ni + (m.ma - m.na) + (m.mc - m.nc)) / m.ni
def recoveredSurvival (m : Means) : ℝ :=
  (3 * recoveredRatio m + 1) / (2 * recoveredRatio m + 1)

def rateA (p : Parameters) (z : ℝ) : ℝ :=
  (p.c * (3 * z - survival p - 2) - denominator p * deltaA p) / (3 * H z)
def rateB (p : Parameters) (z : ℝ) : ℝ :=
  (p.c * (3 * (survival p / z) - survival p - 2) -
    denominator p * deltaC p) / (3 * H (survival p / z))

def reconstruct (p : Parameters) (z : ℝ) : Parameters where
  x := z
  y := survival p / z
  a := rateA p z
  b := rateB p z
  c := p.c
  la := nonmatchA p - (-Real.log z * rateA p z) - 2 * p.c / 3
  lb := nonmatchB p - (-Real.log z * rateA p z) - 2 * p.c / 3
  lc := nonmatchC p - (-Real.log (survival p / z) * rateB p z) - 2 * p.c / 3
  ld := nonmatchD p - (-Real.log (survival p / z) * rateB p z) - 2 * p.c / 3

def logTwo : ℝ := Real.log 2
def shortH : ℝ := logTwo - 1 / 2
def longH : ℝ := 2 * logTwo - 3 / 4

def base (a b : ℝ) : Parameters where
  x := 1 / 2
  y := 1 / 4
  a := a
  b := b
  c := 1
  la := 30
  lb := 30
  lc := 30
  ld := 30

def swappedA (a : ℝ) : ℝ := (a * shortH - 1 / 4) / longH
def swappedB (b : ℝ) : ℝ := (b * longH + 1 / 4) / shortH

def swapped (a b : ℝ) : Parameters where
  x := 1 / 4
  y := 1 / 2
  a := swappedA a
  b := swappedB b
  c := 1
  la := 30 + logTwo * a - 2 * logTwo * swappedA a
  lb := 30 + logTwo * a - 2 * logTwo * swappedA a
  lc := 30 + 2 * logTwo * b - logTwo * swappedB b
  ld := 30 + 2 * logTwo * b - logTwo * swappedB b

structure Weights where
  wa : ℝ
  wb : ℝ
  wc : ℝ
  wd : ℝ
  wi : ℝ

def linearLength (w : Weights) (p : Parameters) : ℝ :=
  w.wa * p.la + w.wb * p.lb + w.wc * p.lc + w.wd * p.ld +
    w.wi * internalLength p

def MomentDetermined (w : Weights) : Prop :=
  ∀ p r : Parameters, Valid p → Valid r → means p = means r →
    linearLength w p = linearLength w r

end
end BalancedMoments
