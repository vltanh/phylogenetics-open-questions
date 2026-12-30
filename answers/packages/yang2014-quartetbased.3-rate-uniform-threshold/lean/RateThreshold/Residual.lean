module

public import RateThreshold.High

@[expose] public section
namespace RateThreshold
open Finset

theorem sum_near {n : ℕ} (x : Fin n → ℝ) (a e : ℝ) (hx : ∀ i, Near a e (x i)) :
    Near (n*a) (n*e) (∑ i, x i) := by
  have m : ∑ _ : Fin n, a = n*a := by simp
  have p : ∑ _ : Fin n, e = n*e := by simp
  unfold Near
  rw [← m,← sum_sub_distrib,← p]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => hx i))

theorem residual_near {p m : ℕ} (K e t : ℝ) (w : Fin p → ℝ) (u : Fin m → ℝ)
    (ht : Near (4*K) e t) (hw : ∀ i, Near (K/2) (5*e/2) (w i))
    (hu : ∀ i, Near 0 (5*e) (u i)) :
    Near (saturatedMean (p+2) K) ((1+5*p/2+5*m)*e) (residual t w u) := by
  have a := abs_le.mp (sum_near w (K/2) (5*e/2) hw)
  have b := abs_le.mp (sum_near u 0 (5*e) hu)
  unfold Near saturatedMean residual
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ht]

theorem only_fraction (n K c : ℝ) (pos : 0 < K)
    (equate : K/2 ≤ c * saturatedMean n K ∧ c * saturatedMean n K ≤ K/2) :
    c * (10-n) = 1 := by
  apply mul_right_cancel₀ pos.ne'
  unfold saturatedMean at equate
  linarith

theorem large_obstruction (n K : ℝ) (pos : 0 < K) (hn : 10 ≤ n)
    (D W c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    c * D < W := by
  have neg : saturatedMean n K ≤ 0 := by
    unfold saturatedMean
    nlinarith
  have small : D ≤ K/8 := by linarith [abs_le.mp hd]
  have h := mul_le_mul_of_nonneg_left small hc.1
  nlinarith [hc.2,abs_le.mp hw]

theorem threshold_exact {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop) :
    passes W D c active truth ↔
      (∀ i, truth i → active i ∧ c*D ≤ W i) ∧
      (∀ i, active i → ¬ truth i → W i < c*D) := by
  constructor
  · intro h
    refine ⟨fun i => (h i).mp, ?_⟩
    intro i a e
    exact lt_of_not_ge fun le => e ((h i).mpr ⟨a,le⟩)
  · rintro ⟨p,q⟩ i
    refine ⟨p i,?_⟩
    rintro ⟨a,z⟩
    by_contra t
    exact not_lt_of_ge z (q i a t)

theorem active_gap {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (p : ¬ truth i) (q : truth j) (a : active i)
    (h : passes W D c active truth) :
    W i < W j := by
  obtain ⟨l,r⟩ := (threshold_exact W D c active truth).mp h
  exact lt_of_lt_of_le (r i a p) (l j q).2

end RateThreshold
