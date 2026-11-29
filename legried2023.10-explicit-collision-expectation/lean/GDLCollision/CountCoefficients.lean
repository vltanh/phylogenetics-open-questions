module

public import GDLCollision.Generating
public import GDLCollision.KernelSeries
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open PowerSeries
namespace GDLCollision

noncomputable def effectiveTail (a p q : ℝ) : ℝ :=
  q + a*((1-p)*(1-q))/(1-a*p)

noncomputable def positiveTailMass (a p q : ℝ) : ℝ :=
  (1-p)*(1-q)/(1-a*p)^2

lemma stemDenom_pos {a p : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hp1 : p ≤ 1) :
    0 < 1-a*p := by
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right ha hp1) ha1)

lemma effectiveTail_eq (a p q : ℝ) (hA : 1-a*p ≠ 0) :
    (q+a*((1-p)*(1-q)-p*q))/(1-a*p) = effectiveTail a p q := by
  unfold effectiveTail
  field_simp [hA]
  <;> ring1

lemma effectiveTail_nonneg {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ effectiveTail a p q := by
  unfold effectiveTail
  exact add_nonneg hq (div_nonneg
    (mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)))
    (stemDenom_pos ha ha1 hp1).le)

lemma effectiveTail_lt_one {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp1 : p ≤ 1) (hq1 : q < 1) :
    effectiveTail a p q < 1 := by
  have hA := stemDenom_pos ha ha1 hp1
  have hpos : 0 < (1-a)*(1-q) := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hq1)
  have hfrac : a*((1-p)*(1-q))/(1-a*p) < 1-q := by
    apply (div_lt_iff₀ hA).mpr
    nlinarith
  unfold effectiveTail
  linarith

lemma positiveTailMass_nonneg {p q a : ℝ} (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    0 ≤ positiveTailMass a p q := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)) (sq_nonneg _)

theorem positiveMass_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMass a p q (s+1) = positiveTailMass a p q * (effectiveTail a p q)^s := by
  by_cases ha0 : a=0
  · subst a
    simp [positiveMass_zero_stem, offspring, positiveTailMass, effectiveTail]
  · have hA : 1-a*p ≠ 0 := ne_of_gt (stemDenom_pos ha ha1 hp1)
    have h := (coefficients_of_linear_identity (massPS a p q) q (1-a*p)
      (q+a*((1-p)*(1-q)-p*q)) hA
      (massPS_rational ha ha1 hp hp1 hq hq1)).2 s
    simp only [massPS, coeff_mk] at h
    rw [mixtureMass_eq_mul_positive ha ha1 hp hp1 hq hq1] at h
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false, zero_add] at h
    have hd : q+a*((1-p)*(1-q)-p*q)-(1-a*p)*q = a*((1-p)*(1-q)) := by ring1
    rw [hd, effectiveTail_eq a p q hA] at h
    apply mul_left_cancel₀ ha0
    calc
      _ = _ := h
      _ = _ := by unfold positiveTailMass; simp only [div_eq_mul_inv]; ring1

theorem positiveMoment_closed {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    positiveMoment a p q (s+1) =
      positiveTailMass a p q * momentCoeff q (effectiveTail a p q) s := by
  by_cases ha0 : a=0
  · subst a
    rw [positiveMoment_zero_stem]
    simp only [effectiveTail, zero_mul, sub_zero, zero_div, add_zero, positiveTailMass,
      one_pow, div_one, momentCoeff_diagonal, offspring, Nat.cast_add, Nat.cast_one]
    ring1
  · have hA : 1-a*p ≠ 0 := ne_of_gt (stemDenom_pos ha ha1 hp1)
    have h := (coefficients_of_rational_identity (momentPS a p q) q (1-a*p)
      (q+a*((1-p)*(1-q)-p*q)) (a*(1-p)*(1-q)) hA
      (momentPS_rational ha ha1 hp hp1 hq hq1)).2 s
    simp only [momentPS, coeff_mk] at h
    rw [mixtureMoment_eq_mul_positive ha ha1 hp hp1 hq hq1,
      effectiveTail_eq a p q hA] at h
    apply mul_left_cancel₀ ha0
    calc
      _ = _ := h
      _ = _ := by unfold positiveTailMass; simp only [div_eq_mul_inv]; ring1

end GDLCollision
