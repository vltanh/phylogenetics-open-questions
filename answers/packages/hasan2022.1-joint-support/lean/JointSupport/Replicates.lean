module

public import JointSupport.Mixture

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section
variable {Ω Ω' C I : Type*} [Fintype Ω] [Fintype Ω'] [Fintype C]

theorem product_mean_mul (p : Law Ω) (q : Law Ω') (f : Ω → ℝ) (g : Ω' → ℝ) :
    mean (productLaw p q) (fun x => f x.1 * g x.2) = mean p f * mean q g := by
  simp only [mean, productLaw, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _; ring

theorem product_mean_left (p : Law Ω) (q : Law Ω') (f : Ω → ℝ) :
    mean (productLaw p q) (fun x => f x.1) = mean p f := by
  simpa using product_mean_mul p q f (fun _ => 1)

theorem product_mean_right (p : Law Ω) (q : Law Ω') (g : Ω' → ℝ) :
    mean (productLaw p q) (fun x => g x.2) = mean q g := by
  simpa using product_mean_mul p q (fun _ => 1) g

theorem product_sum_covariance (p : Law Ω) (q : Law Ω') (f g : Ω → ℝ)
    (f' g' : Ω' → ℝ) :
    covariance (productLaw p q) (fun x => f x.1+f' x.2) (fun x => g x.1+g' x.2) =
      covariance p f g + covariance q f' g' := by
  have he : (fun x : Ω × Ω' => (f x.1+f' x.2)*(g x.1+g' x.2)) =
      (fun x => f x.1*g x.1 + f x.1*g' x.2 + g x.1*f' x.2 + f' x.2*g' x.2) := by
    funext x; ring
  unfold covariance
  rw [he]
  simp only [mean_add, product_mean_mul, product_mean_left, product_mean_right]
  rw [product_mean_left p q (fun x => f x * g x), product_mean_right p q (fun x => f' x * g' x)]
  ring

theorem covariance_scaled (p : Law Ω) (f g : Ω → ℝ) (a b : ℝ) :
    covariance p (fun x => a*f x) (fun x => b*g x) = a*b*covariance p f g := by
  unfold covariance
  have h : (fun x => (a*f x)*(b*g x)) = (fun x => (a*b)*(f x*g x)) := by
    funext x; ring
  rw [h, mean_smul, mean_smul, mean_smul]
  ring

theorem repeated_sum_mean (p : Law Ω) (f : Ω → ℝ) (n : ℕ) :
    mean (repeatLaw p n) (repeatedSum f n) = (n:ℝ)*mean p f := by
  induction n with
  | zero => simp [repeatedSum, mean_const]
  | succ n ih =>
    change mean (productLaw (repeatLaw p n) p)
      (fun x => repeatedSum f n x.1+f x.2) = _
    rw [mean_add, product_mean_left, product_mean_right, ih]
    push_cast
    ring

theorem repeated_sum_covariance (p : Law Ω) (f g : Ω → ℝ) (n : ℕ) :
    covariance (repeatLaw p n) (repeatedSum f n) (repeatedSum g n) =
      (n:ℝ)*covariance p f g := by
  induction n with
  | zero => simp [repeatedSum, covariance, mean]
  | succ n ih =>
    change covariance (productLaw (repeatLaw p n) p)
      (fun x => repeatedSum f n x.1+f x.2)
      (fun x => repeatedSum g n x.1+g x.2) = _
    rw [product_sum_covariance, ih]
    push_cast
    ring

/-- Proposition 11(a): the exact mean of a literal independent site average. -/
theorem iid_average_mean (p : Law Ω) (f : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    mean (repeatLaw p n) (repeatedAverage f n) = mean p f := by
  unfold repeatedAverage
  rw [mean_smul, repeated_sum_mean]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [h]

/-- Proposition 11(b): exact covariance of a literal independent site average. -/
theorem iid_average_covariance (p : Law Ω) (f g : Ω → ℝ) (n : ℕ) (hn : 0 < n) :
    covariance (repeatLaw p n) (repeatedAverage f n) (repeatedAverage g n) =
      covariance p f g / (n:ℝ) := by
  unfold repeatedAverage
  rw [covariance_scaled, repeated_sum_covariance]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [h]

/-- Proposition 11(c): a class chosen once per alignment has an unscaled between-class term. -/
theorem global_class_average_covariance (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i j : I) (n : ℕ) (hn : 0 < n) :
    covariance (mixtureLaw w (fun c => repeatLaw (p c) n))
      (fun x => repeatedAverage (f x.1 i) n x.2)
      (fun x => repeatedAverage (f x.1 j) n x.2) =
      (∑ c, w.mass c * (covariance (p c) (f c i) (f c j) / (n:ℝ))) +
      ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
        (mean (p c) (f c j) - mixtureMean w p f j) := by
  rw [mixture_covariance w (fun c => repeatLaw (p c) n) (fun c i => repeatedAverage (f c i) n) i j]
  simp only [iid_average_covariance _ _ _ n hn, iid_average_mean _ _ n hn, mixtureMean]

end
end JointSupport
