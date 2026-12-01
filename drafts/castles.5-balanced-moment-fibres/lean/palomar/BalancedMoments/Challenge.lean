module
public import Mathlib

@[expose] public noncomputable section
open Filter Topology
namespace BalancedMomentsChallenge

/-! The published balanced-quartet conditional first-moment model of
Tabatabaee--Zhang--Warnow--Mirarab (2023), in survival coordinates. -/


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

theorem difference_identity (p : Parameters) :
    deltaI p + deltaA p + deltaC p =
      p.c * (survival p - 1) / denominator p := by
  sorry

theorem published_internal_formula (p : Parameters) (hd : denominator p ≠ 0) :
    (means p).mi =
      (3 * p.x * (p.a - p.c) + p.c * survival p +
       3 * p.y * (p.b - p.c) +
       3 * (leftLength p + rightLength p - p.a - p.b + 2 * p.c)) /
      denominator p := by
  sorry

theorem published_terminal_formula (p : Parameters) (hd : denominator p ≠ 0) :
    (means p).ma = p.la +
      (survival p * (-6 * leftLength p - 7 * p.c) +
       9 * ((1 - p.x) * p.a + p.c * p.x)) / (3 * denominator p) := by
  sorry

theorem recovered_survival {p : Parameters} (hp : Valid p) :
    recoveredSurvival (means p) = survival p := by
  sorry

theorem recovered_ratio_bounds {p : Parameters} (hp : Valid p) :
    -(1 : ℝ) / 3 < recoveredRatio (means p) ∧ recoveredRatio (means p) < 0 := by
  sorry

theorem same_means_iff {p r : Parameters} (hp : Valid p) (hr : Valid r) :
    means p = means r ↔
      p.c = r.c ∧ survival p = survival r ∧
      deltaA p = deltaA r ∧ deltaC p = deltaC r ∧
      nonmatchA p = nonmatchA r ∧ nonmatchB p = nonmatchB r ∧
      nonmatchC p = nonmatchC r ∧ nonmatchD p = nonmatchD r := by
  sorry

theorem reconstruct_means {p : Parameters} (hp : Valid p) {z : ℝ}
    (hz : survival p < z) (hz1 : z < 1) : means (reconstruct p z) = means p := by
  sorry

theorem reconstruct_self {p : Parameters} (hp : Valid p) : reconstruct p p.x = p := by
  sorry

theorem complete_positive_fibre {p r : Parameters} (hp : Valid p) (hr : Valid r) :
    means p = means r ↔
      ∃ z : ℝ, survival p < z ∧ z < 1 ∧ reconstruct p z = r := by
  sorry

theorem fibre_coordinate_unique (p : Parameters) {z w : ℝ}
    (h : reconstruct p z = reconstruct p w) : z = w := by
  sorry

theorem open_fibre_interval {p : Parameters} (hp : Valid p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - p.x| < ε →
      Valid (reconstruct p z) ∧ means (reconstruct p z) = means p := by
  sorry

theorem every_positive_point_ambiguous {p : Parameters} (hp : Valid p) :
    ∃ r : Parameters, Valid r ∧ means r = means p ∧ r ≠ p := by
  sorry

theorem swapped_valid {a b : ℝ} (ha : 10 ≤ a) (ha1 : a ≤ 11)
    (hb : 10 ≤ b) (hb1 : b ≤ 11) : Valid (swapped a b) := by
  sorry

theorem swapped_same_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    means (swapped a b) = means (base a b) := by
  sorry

theorem positive_length_counterexample :
    Valid (base 10 10) ∧ Valid (swapped 10 10) ∧
    means (base 10 10) = means (swapped 10 10) ∧
    internalLength (base 10 10) < internalLength (swapped 10 10) := by
  sorry

theorem moment_determined_iff (w : Weights) :
    MomentDetermined w ↔ w.wi = w.wa + w.wb ∧ w.wi = w.wc + w.wd := by
  sorry

theorem cross_cherry_path (p : Parameters) :
    p.la + internalLength p + p.lc = nonmatchA p + nonmatchC p - 4 * p.c / 3 := by
  sorry

theorem cross_cherry_basis (w : Weights) (p : Parameters)
    (ha : w.wi = w.wa + w.wb) (hc : w.wi = w.wc + w.wd) :
    linearLength w p =
      (w.wa - w.wd) * (p.la + internalLength p + p.lc) +
      w.wd * (p.la + internalLength p + p.ld) +
      w.wb * (p.lb + internalLength p + p.lc) := by
  sorry

theorem no_internal_inverse :
    ¬ ∃ f : Means → ℝ, ∀ p : Parameters, Valid p → f (means p) = internalLength p := by
  sorry

end BalancedMomentsChallenge
