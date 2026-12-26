module

public import JointSupport.Source

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section
variable {Ω V Z S : Type*} [Fintype Ω] [Fintype Z] [Fintype S] [DecidableEq S]

/-- Lemma 2(a): an explicit categorical covariance factor, including zero probabilities. -/
theorem root_factor (p : Law S) :
    IsStateFactor p (fun (_ : Unit) x => x) (fun _ => rootFactor p) := by
  intro v w b d
  rw [indicator_covariance]
  have hm : ∀ a, marginal p id a = p.mass a := by
    intro a; simp [marginal, mean]
  change ∀ a, marginal p (fun x => x) a = p.mass a at hm
  rw [hm, hm]
  symm
  calc
    _ = ∑ z, p.mass z * (delta z b - p.mass b) * (delta z d - p.mass d) := by
      apply Finset.sum_congr rfl; intro z _
      exact sqrt_pair _ _ _ (p.nonneg z)
    _ = _ := centered_indicator_sum p b d

/-- Lemma 2(b): the innovation factor is positive semidefinite by construction. -/
theorem innovation_gram (m : S → ℝ) (hm : ∀ a, 0 ≤ m a)
    (P : Kernel S) (b d : S) :
    (∑ z : S × S, innovation m P b z * innovation m P d z) =
      delta b d * nextMass m P b - ∑ a, m a * P.entry a b * P.entry a d := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, m a * (delta b d * P.entry a b - P.entry a b * P.entry a d) := by
      apply Finset.sum_congr rfl; intro a _
      let p : Law S := ⟨P.entry a, P.nonneg a, P.total a⟩
      calc
        _ = m a * ∑ c, P.entry a c * (delta c b - P.entry a b) *
            (delta c d - P.entry a d) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          unfold innovation
          rw [sqrt_pair _ _ _ (mul_nonneg (hm a) (P.nonneg a c))]
          ring
        _ = _ := by
          have h := centered_indicator_sum p b d
          change (∑ c, P.entry a c * (delta c b - P.entry a b) *
            (delta c d - P.entry a d)) = _ at h
          rw [h]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, nextMass, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring

/-- Propagating a categorical covariance through a transition matrix. -/
theorem transport_indicator_covariance (m : S → ℝ) (P : Kernel S) (b d : S) :
    (∑ a, ∑ c, P.entry a b * P.entry c d * (delta a c * m a - m a * m c)) =
      (∑ a, m a * P.entry a b * P.entry a d) - nextMass m P b * nextMass m P d := by
  classical
  calc
    _ = (∑ a, ∑ c, m a * P.entry a b * P.entry c d * delta a c) -
        ∑ a, ∑ c, (m a * P.entry a b) * (m c * P.entry c d) := by
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _; ring
    _ = _ := by
      simp only [delta, mul_ite, mul_one, mul_zero]
      simp [nextMass, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- Theorem 3: one true nucleotide-process extension preserves the covariance factor.
Repeated application to `root_factor` covers any finite rooted tree in parent-before-child order. -/
theorem extend_factor (p : Law Ω) (X : V → Ω → S) (parent : V) (P : Kernel S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) :
    IsStateFactor (extendLaw p (X parent) P) (extendStates X)
      (extendFactor p X parent P F) := by
  intro v w b d
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      simpa [extendStates, extendFactor, Fintype.sum_sum_type] using
        (extend_old_covariance p (X parent) P
          (fun x => delta (X v x) b) (fun x => delta (X w x) d)).trans (hF v w b d)
    | inr u =>
      simp only [extendStates, extendFactor, Fintype.sum_sum_type, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [extend_cross_covariance p (X parent) P (fun x => delta (X v x) b) d]
      unfold IsStateFactor at hF
      simp_rw [hF]
      calc
        _ = ∑ a, ∑ z, P.entry a d * (F v b z * F parent a z) := by
          simp_rw [Finset.mul_sum]
        _ = ∑ z, ∑ a, F v b z * (P.entry a d * F parent a z) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro a _; ring
        _ = _ := by simp_rw [Finset.mul_sum]
  | inr u =>
    cases w with
    | inl w =>
      rw [covariance_comm]
      simp only [extendStates, extendFactor, Fintype.sum_sum_type, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [extend_cross_covariance p (X parent) P (fun x => delta (X w x) d) b]
      unfold IsStateFactor at hF
      simp_rw [hF]
      calc
        _ = ∑ a, ∑ z, P.entry a b * (F w d z * F parent a z) := by
          simp_rw [Finset.mul_sum]
        _ = ∑ z, ∑ a, (P.entry a b * F parent a z) * F w d z := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro a _; ring
        _ = _ := by simp_rw [Finset.sum_mul]
    | inr u' =>
      simp only [extendStates, extendFactor, Fintype.sum_sum_type]
      rw [extend_new_covariance, innovation_gram _ (marginal_nonneg p (X parent))]
      rw [gram_linear]
      have hc : ∀ a c, (∑ z, F parent a z * F parent c z) =
          delta a c * marginal p (X parent) a -
            marginal p (X parent) a * marginal p (X parent) c := by
        intro a c
        rw [← hF parent parent a c, indicator_covariance]
      simp_rw [hc]
      rw [transport_indicator_covariance]
      ring

/-- Theorem 4: all real leaf scores inherit the same factor. -/
theorem score_factor (p : Law Ω) (X : V → Ω → S)
    (F : V → S → Z → ℝ) (hF : IsStateFactor p X F) (f : V → S → ℝ) (v w : V) :
    covariance p (fun x => f v (X v x)) (fun x => f w (X w x)) =
      ∑ z, scoreFactor F f v z * scoreFactor F f w z := by
  classical
  have he : ∀ i, (fun x => f i (X i x)) =
      (fun x => ∑ b, f i b * delta (X i x) b) := by
    intro i; funext x; simp [delta, eq_comm]
  rw [he v, he w, covariance_linear]
  unfold IsStateFactor at hF
  simp_rw [hF]
  exact (gram_linear (f v) (f w) (F v) (F w)).symm

end
end JointSupport
