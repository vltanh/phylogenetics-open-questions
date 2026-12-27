module

public import GDLCollision.Mixture
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

open scoped BigOperators
open PowerSeries

namespace GDLCollision

noncomputable def offspringPS (p q : ℝ) : PowerSeries ℝ := mk (offspring p q)
noncomputable def markedPS (p q : ℝ) : PowerSeries ℝ :=
  mk fun j => (j:ℝ)^2 * offspring p q j
noncomputable def massPS (a p q : ℝ) : PowerSeries ℝ := mk (mixtureMass a p q)
noncomputable def momentPS (a p q : ℝ) : PowerSeries ℝ := mk (mixtureMoment a p q)

lemma coeff_mul_range (f g : PowerSeries ℝ) (s : ℕ) :
    coeff s (f*g) = ∑ j ∈ Finset.range (s+1), coeff j f * coeff (s-j) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

lemma massPS_renewal {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-C a*offspringPS p q)*massPS a p q = 1 := by
  apply PowerSeries.ext
  intro s
  rw [sub_mul, one_mul, mul_assoc]
  simp only [map_sub, coeff_C_mul, coeff_mul_range, massPS, offspringPS,
    coeff_mk, coeff_one]
  have h := mixtureMass_recurrence ha ha1 hp hp1 hq hq1 s
  linarith

lemma momentPS_renewal {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-C a*offspringPS p q)*momentPS a p q = C a*markedPS p q*massPS a p q := by
  apply PowerSeries.ext
  intro s
  rw [sub_mul, one_mul, mul_assoc, mul_assoc]
  simp only [map_sub, coeff_C_mul, coeff_mul_range, massPS, momentPS,
    offspringPS, markedPS, coeff_mk]
  have h := mixtureMoment_recurrence ha ha1 hp hp1 hq hq1 s
  have hs : (∑ j ∈ Finset.range (s+1), offspring p q j *
      ((j:ℝ)^2 * mixtureMass a p q (s-j) + mixtureMoment a p q (s-j))) =
      (∑ j ∈ Finset.range (s+1), ((j:ℝ)^2*offspring p q j)*mixtureMass a p q (s-j)) +
      ∑ j ∈ Finset.range (s+1), offspring p q j * mixtureMoment a p q (s-j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring1
  rw [hs] at h
  linarith

lemma momentPS_squared_renewal {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-C a*offspringPS p q)^2*momentPS a p q = C a*markedPS p q := by
  have hD := massPS_renewal ha ha1 hp hp1 hq hq1
  have hM := momentPS_renewal ha ha1 hp hp1 hq hq1
  calc
    _ = (1-C a*offspringPS p q)*((1-C a*offspringPS p q)*momentPS a p q) := by ring1
    _ = (1-C a*offspringPS p q)*(C a*markedPS p q*massPS a p q) := by rw [hM]
    _ = (C a*markedPS p q)*((1-C a*offspringPS p q)*massPS a p q) := by ring1
    _ = C a*markedPS p q := by rw [hD]; ring1

lemma offspringPS_rational (p q : ℝ) :
    (1-C q*X)*offspringPS p q = C p+C ((1-p)*(1-q)-p*q)*X := by
  apply PowerSeries.ext
  intro s
  rw [sub_mul, one_mul, mul_assoc]
  simp only [(coeff (R := ℝ) s).map_sub, (coeff (R := ℝ) s).map_add, coeff_C_mul, coeff_C, coeff_X]
  cases s with
  | zero => simp [offspringPS, offspring]
  | succ s =>
    cases s with
    | zero => simp [offspringPS, offspring, coeff_succ_X_mul]; ring1
    | succ s =>
      simp [offspringPS, offspring, coeff_succ_X_mul, pow_succ, Nat.add_assoc]
      ring1

lemma massPS_rational {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (C (1-a*p)-C (q+a*((1-p)*(1-q)-p*q))*X)*massPS a p q = 1-C q*X := by
  have hX := offspringPS_rational p q
  have hD := massPS_renewal ha ha1 hp hp1 hq hq1
  have hL : (1-C q*X)*(1-C a*offspringPS p q) =
      C (1-a*p)-C (q+a*((1-p)*(1-q)-p*q))*X := by
    calc
      _ = (1-C q*X)-C a*((1-C q*X)*offspringPS p q) := by ring1
      _ = _ := by rw [hX]; simp only [map_sub, map_add, map_mul, map_one]; ring1
  rw [← hL, mul_assoc, hD, mul_one]

lemma markedPS_rational (p q : ℝ) :
    (1-C q*X)^3*markedPS p q = C ((1-p)*(1-q))*X*(1+C q*X) := by
  have hexpand : (1-C q*X)^3*markedPS p q =
      markedPS p q - C (3*q)*(X^1*markedPS p q) +
      C (3*q^2)*(X^2*markedPS p q) - C (q^3)*(X^3*markedPS p q) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring1
  have hrhs : C ((1-p)*(1-q))*X*(1+C q*X) =
      C ((1-p)*(1-q))*X^1 + C ((1-p)*(1-q)*q)*X^2 := by
    simp only [map_mul]
    ring1
  rw [hexpand, hrhs]
  apply PowerSeries.ext
  intro s
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow]
  rcases s with _ | (_ | (_ | (_ | s)))
  all_goals
    simp [markedPS, offspring, pow_succ, Nat.cast_add, Nat.add_assoc]
    <;> ring1

lemma momentPS_rational {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-C q*X)*(C (1-a*p)-C (q+a*((1-p)*(1-q)-p*q))*X)^2*momentPS a p q =
      C (a*(1-p)*(1-q))*X*(1+C q*X) := by
  have hX := offspringPS_rational p q
  have hY := markedPS_rational p q
  have hM := momentPS_squared_renewal ha ha1 hp hp1 hq hq1
  have hL : (1-C q*X)*(1-C a*offspringPS p q) =
      C (1-a*p)-C (q+a*((1-p)*(1-q)-p*q))*X := by
    calc
      _ = (1-C q*X)-C a*((1-C q*X)*offspringPS p q) := by ring1
      _ = _ := by rw [hX]; simp only [map_sub, map_add, map_mul, map_one]; ring1
  rw [← hL]
  calc
    _ = (1-C q*X)^3*((1-C a*offspringPS p q)^2*momentPS a p q) := by ring1
    _ = (1-C q*X)^3*(C a*markedPS p q) := by rw [hM]
    _ = C a*((1-C q*X)^3*markedPS p q) := by ring1
    _ = _ := by rw [hY]; simp only [map_mul]; ring1

end GDLCollision
