module

public import JointSupport.Defs

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section
variable {Ω Ω' S A B Z : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]

@[simp] theorem sum_delta (f : S → ℝ) (b : S) :
    (∑ a, f a * delta a b) = f b := by
  classical
  simp [delta]

@[simp] theorem sum_delta_left (f : S → ℝ) (b : S) :
    (∑ a, delta a b * f a) = f b := by
  classical
  simp [delta]

omit [Fintype S] in
@[simp] theorem delta_mul (a b d : S) :
    delta a b * delta a d = delta b d * delta a b := by
  by_cases h : a = b
  · subst a; simp [delta]
  · simp [delta, h]

theorem mean_add (p : Law Ω) (f g : Ω → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p : Law Ω) (f g : Ω → ℝ) :
    mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_smul (p : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    mean p (fun x => c * f x) = c * mean p f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

@[simp] theorem mean_const (p : Law Ω) (c : ℝ) : mean p (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, p.total]

theorem mean_sum [Fintype A] (p : Law Ω) (f : A → Ω → ℝ) :
    mean p (fun x => ∑ a, f a x) = ∑ a, mean p (f a) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem covariance_comm (p : Law Ω) (f g : Ω → ℝ) :
    covariance p f g = covariance p g f := by
  simp [covariance, mul_comm]

theorem covariance_sum_right [Fintype A] (p : Law Ω) (f : Ω → ℝ)
    (c : A → ℝ) (g : A → Ω → ℝ) :
    covariance p f (fun x => ∑ a, c a * g a x) =
      ∑ a, c a * covariance p f (g a) := by
  unfold covariance
  simp only [Finset.mul_sum, mean_sum, mean_smul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    rw [← mean_smul]
    congr 1; funext x; ring
  · apply Finset.sum_congr rfl; intro a _; ring

theorem covariance_linear [Fintype A] [Fintype B] (p : Law Ω)
    (c : A → ℝ) (d : B → ℝ) (f : A → Ω → ℝ) (g : B → Ω → ℝ) :
    covariance p (fun x => ∑ a, c a * f a x) (fun x => ∑ b, d b * g b x) =
      ∑ a, ∑ b, c a * d b * covariance p (f a) (g b) := by
  rw [covariance_comm, covariance_sum_right]
  apply Finset.sum_congr rfl; intro a _
  rw [covariance_comm, covariance_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _; ring

omit [Fintype S] in
theorem marginal_nonneg (p : Law Ω) (X : Ω → S) (b : S) :
    0 ≤ marginal p X b := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (p.nonneg x) (by simp only [delta]; split_ifs <;> norm_num)

theorem marginal_total (p : Law Ω) (X : Ω → S) :
    ∑ b, marginal p X b = 1 := by
  classical
  unfold marginal mean
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simpa [delta] using p.total

theorem marginal_function (p : Law Ω) (X : Ω → S) (f : S → ℝ) :
    (∑ a, marginal p X a * f a) = mean p (fun x => f (X x)) := by
  classical
  unfold marginal mean
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  simp only [mul_assoc, ← Finset.mul_sum]
  simp [delta, eq_comm]

omit [Fintype S] in
theorem indicator_covariance (p : Law Ω) (X : Ω → S) (b d : S) :
    covariance p (fun x => delta (X x) b) (fun x => delta (X x) d) =
      delta b d * marginal p X b - marginal p X b * marginal p X d := by
  unfold covariance marginal
  simp_rw [delta_mul]
  rw [mean_smul]

theorem centered_indicator_sum (p : Law S) (b d : S) :
    (∑ z, p.mass z * (delta z b - p.mass b) * (delta z d - p.mass d)) =
      delta b d * p.mass b - p.mass b * p.mass d := by
  calc
    _ = ∑ z, (delta b d * (p.mass z * delta z b) -
        p.mass d * (p.mass z * delta z b) -
        p.mass b * (p.mass z * delta z d) + (p.mass b * p.mass d) * p.mass z) := by
      apply Finset.sum_congr rfl; intro z _
      calc
        _ = p.mass z * (delta z b * delta z d) -
            p.mass d * (p.mass z * delta z b) -
            p.mass b * (p.mass z * delta z d) +
            (p.mass b * p.mass d) * p.mass z := by ring
        _ = _ := by rw [delta_mul]; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_delta, p.total]
      ring

theorem sqrt_pair (x u v : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x * u) * (Real.sqrt x * v) = x * u * v := by
  calc
    _ = (Real.sqrt x)^2 * u * v := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

theorem gram_linear [Fintype A] [Fintype B] [Fintype Z]
    (c : A → ℝ) (d : B → ℝ) (F : A → Z → ℝ) (G : B → Z → ℝ) :
    (∑ z, (∑ a, c a * F a z) * (∑ b, d b * G b z)) =
      ∑ a, ∑ b, c a * d b * (∑ z, F a z * G b z) := by
  calc
    _ = ∑ z, ∑ a, ∑ b, (c a * F a z) * (d b * G b z) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ z, (c a * F a z) * (d b * G b z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro z _; ring

end
end JointSupport
