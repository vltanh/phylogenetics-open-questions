module
public import FastMulRFSCritical.Laws

@[expose] public noncomputable section

namespace FastMulRFSCritical

namespace Moments

variable {Ω : Type} [Fintype Ω]

private lemma avg_const (μ : Law Ω) (a : ℝ) : avg μ (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, μ.total, one_mul]

private lemma avg_add (μ : Law Ω) (f g : Ω → ℝ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

private lemma avg_mul (μ : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    avg μ (fun x => a * f x) = a * avg μ f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma iid_const (μ : Law Ω) (n : ℕ) (a : ℝ) : iid μ n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iid, avg_const, ih]

lemma iid_add (μ : Law Ω) (n : ℕ) (f g : List Ω → ℝ) :
    iid μ n (fun xs => f xs + g xs) = iid μ n f + iid μ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [iid, avg_add, ih]

lemma iid_mul (μ : Law Ω) (n : ℕ) (a : ℝ) (f : List Ω → ℝ) :
    iid μ n (fun xs => a * f xs) = a * iid μ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [iid, avg_mul, ih]

omit [Fintype Ω] in
private lemma total_cons (f : Ω → ℝ) (x : Ω) (xs : List Ω) :
    total f (x :: xs) = f x + total f xs := by
  simp [total]

lemma iid_centered (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (n : ℕ) :
    iid μ n (total f) = 0 := by
  induction n with
  | zero => simp [iid, total]
  | succ n ih => simp only [iid, total_cons, avg_add, avg_const, hz, zero_add, ih]

private lemma shift_two (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (t : ℝ) :
    avg μ (fun x => (f x + t)^2) = avg μ (fun x => (f x)^2) + t^2 := by
  have h (x : Ω) : (f x + t)^2 = (f x)^2 + (2*t)*f x + t^2 := by ring
  simp only [h, avg_add, avg_mul, avg_const, hz, mul_zero, add_zero]

private lemma shift_four (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (t : ℝ) :
    avg μ (fun x => (f x + t)^4) =
      avg μ (fun x => (f x)^4) + (4 * avg μ (fun x => (f x)^3))*t +
      (6 * avg μ (fun x => (f x)^2))*t^2 + t^4 := by
  have h (x : Ω) : (f x + t)^4 =
      (f x)^4 + (4*t)*(f x)^3 + (6*t^2)*(f x)^2 + (4*t^3)*f x + t^4 := by ring
  simp only [h, avg_add, avg_mul, avg_const, hz]
  ring

end Moments

open Moments

theorem secondMoment {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (n : ℕ) :
    iid μ n (fun xs => (total f xs)^2) = (n : ℝ) * avg μ (fun x => (f x)^2) := by
  induction n with
  | zero => simp [iid, total]
  | succ n ih =>
    simp only [iid, total_cons, shift_two μ f hz, iid_add, iid_const, ih, Nat.cast_succ]
    ring

theorem fourthMoment {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) (hz : avg μ f = 0) (n : ℕ) :
    iid μ n (fun xs => (total f xs)^4) = (n : ℝ) * avg μ (fun x => (f x)^4) +
      3*(n : ℝ)*(n-1)*(avg μ (fun x => (f x)^2))^2 := by
  induction n with
  | zero => simp [iid, total]
  | succ n ih =>
    simp only [iid, total_cons, shift_four μ f hz, iid_add, iid_const, iid_mul, iid_centered μ f hz,
      secondMoment μ f hz, ih, Nat.cast_succ]
    ring

end FastMulRFSCritical
