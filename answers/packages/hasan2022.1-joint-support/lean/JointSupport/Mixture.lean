module

public import JointSupport.Factor

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section
variable {Ω C Z I S : Type*} [Fintype Ω] [Fintype C] [Fintype Z]

/-- A finite-source centered covariance identity. -/
theorem covariance_centered (p : Law Ω) (f g : Ω → ℝ) :
    covariance p f g =
      ∑ x, p.mass x * (f x - mean p f) * (g x - mean p g) := by
  symm
  calc
    _ = ∑ x, (p.mass x * (f x * g x) -
        mean p g * (p.mass x * f x) - mean p f * (p.mass x * g x) +
        (mean p f * mean p g) * p.mass x) := by
      apply Finset.sum_congr rfl; intro x _; ring
    _ = mean p (fun x => f x * g x) - mean p g * mean p f -
        mean p f * mean p g + (mean p f * mean p g) * (∑ x, p.mass x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    _ = _ := by rw [p.total]; unfold covariance; ring

/-- Lemma 5(a): literal finite mixture expectation. -/
theorem mixture_mean (w : Law C) (p : C → Law Ω) (f : C → Ω → ℝ) :
    mean (mixtureLaw w p) (fun x => f x.1 x.2) =
      ∑ c, w.mass c * mean (p c) (f c) := by
  simp only [mean, mixtureLaw, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro x _; ring

/-- Lemma 5(b): within-class and between-class covariance are both required. -/
theorem mixture_covariance (w : Law C) (p : C → Law Ω)
    (f : C → I → Ω → ℝ) (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      (∑ c, w.mass c * covariance (p c) (f c i) (f c j)) +
      ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
        (mean (p c) (f c j) - mixtureMean w p f j) := by
  have hcenter := covariance_centered w
    (fun c => mean (p c) (f c i)) (fun c => mean (p c) (f c j))
  change covariance w (fun c => mean (p c) (f c i))
      (fun c => mean (p c) (f c j)) =
    ∑ c, w.mass c * (mean (p c) (f c i) - mixtureMean w p f i) *
      (mean (p c) (f c j) - mixtureMean w p f j) at hcenter
  rw [← hcenter]
  unfold covariance
  rw [mixture_mean w p (fun c x => f c i x * f c j x),
    mixture_mean w p (fun c => f c i), mixture_mean w p (fun c => f c j)]
  simp only [mean, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Theorem 6: the explicit class factor realizes the covariance of the actual mixture law. -/
theorem mixture_factor (w : Law C) (p : C → Law Ω) (f : C → I → Ω → ℝ)
    (F : C → I → Z → ℝ)
    (hF : ∀ c i j, covariance (p c) (f c i) (f c j) = ∑ z, F c i z * F c j z)
    (i j : I) :
    covariance (mixtureLaw w p) (fun x => f x.1 i x.2) (fun x => f x.1 j x.2) =
      ∑ z : C × (Z ⊕ Unit), mixtureFactor w p f F i z * mixtureFactor w p f F j z := by
  rw [mixture_covariance, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, mixtureFactor]
  simp_rw [sqrt_pair _ _ _ (w.nonneg _)]
  simp only [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  rw [hF]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _; ring

/-- Corollary 7: the covariance matrix produced by a factor is positive semidefinite. -/
theorem gram_nonnegative [Fintype I] (F : I → Z → ℝ) (a : I → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (∑ z, F i z * F j z) := by
  rw [← gram_linear a a F F]
  apply Finset.sum_nonneg; intro z _
  exact mul_self_nonneg _

/-- Corollary 7: arbitrary coordinate scaling preserves the factor identity. -/
theorem scaled_gram (F : I → Z → ℝ) (s : I → ℝ) (i j : I) :
    (∑ z, (s i * F i z) * (s j * F j z)) =
      s i * s j * (∑ z, F i z * F j z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _; ring

/-- Proposition 8: the innovation can be applied in O(r^2) arithmetic operations for all b. -/
theorem innovation_aggregate [Fintype S] [DecidableEq S]
    (m : S → ℝ) (P : Kernel S) (z : S × S → ℝ) (b : S) :
    (∑ t : S × S, innovation m P b t * z t) =
      (∑ a, Real.sqrt (m a * P.entry a b) * z (a,b)) -
      ∑ a, P.entry a b * (∑ c, Real.sqrt (m a * P.entry a c) * z (a,c)) := by
  classical
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  calc
    _ = (∑ c, (Real.sqrt (m a * P.entry a c) * z (a,c)) * delta c b) -
        P.entry a b * (∑ c, Real.sqrt (m a * P.entry a c) * z (a,c)) := by
      simp only [innovation, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro c _; ring
    _ = _ := by rw [sum_delta]

end
end JointSupport
