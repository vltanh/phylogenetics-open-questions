module

public import JointSupport.Moments

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section
variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- Lemma 1(a): literal finite source extension preserves every old expectation. -/
theorem extend_old_mean (p : Law Ω) (X : Ω → S) (P : Kernel S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1) = mean p f := by
  unfold mean
  simp only [extendLaw, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  calc
    _ = p.mass x * f x * ∑ b, P.entry (X x) b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    _ = _ := by rw [P.total, mul_one]

/-- Lemma 1(b): a new-state indicator has its actual conditional transition mean. -/
theorem extend_indicator_mean (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (b : S) (f : Ω → ℝ) :
    mean (extendLaw p X P) (fun x => f x.1 * delta x.2 b) =
      mean p (fun x => f x * P.entry (X x) b) := by
  unfold mean
  simp only [extendLaw, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  calc
    _ = p.mass x * f x * ∑ c, P.entry (X x) c * delta c b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; ring
    _ = _ := by rw [sum_delta]; ring

/-- Lemma 1(c): the new nucleotide marginal is computed from the parent marginal. -/
theorem extend_marginal (p : Law Ω) (X : Ω → S) (P : Kernel S) (b : S) :
    marginal (extendLaw p X P) Prod.snd b = nextMass (marginal p X) P b := by
  unfold marginal nextMass
  have h := extend_indicator_mean p X P b (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  exact (marginal_function p X (fun a => P.entry a b)).symm

omit [DecidableEq S] in
/-- Lemma 1(d): old pair covariances are unchanged under source extension. -/
theorem extend_old_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f g : Ω → ℝ) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => g x.1) =
      covariance p f g := by
  unfold covariance
  rw [extend_old_mean p X P (fun z => f z * g z), extend_old_mean, extend_old_mean]

/-- Lemma 1(e): the true old/new covariance, derived from the finite nucleotide law. -/
theorem extend_cross_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S)
    (f : Ω → ℝ) (b : S) :
    covariance (extendLaw p X P) (fun x => f x.1) (fun x => delta x.2 b) =
      ∑ a, P.entry a b * covariance p f (fun x => delta (X x) a) := by
  have hi : mean (extendLaw p X P) (fun x => delta x.2 b) =
      mean p (fun x => P.entry (X x) b) := by
    simpa using extend_indicator_mean p X P b (fun _ => 1)
  have hc : covariance (extendLaw p X P) (fun x => f x.1)
      (fun x => delta x.2 b) = covariance p f (fun x => P.entry (X x) b) := by
    unfold covariance
    rw [extend_indicator_mean, extend_old_mean, hi]
  rw [hc]
  have he : (fun x => P.entry (X x) b) =
      (fun x => ∑ a, P.entry a b * delta (X x) a) := by
    funext x
    classical
    simp [delta, eq_comm]
  rw [he, covariance_sum_right]

/-- Lemma 1(f): covariance at the newly created node. -/
theorem extend_new_covariance (p : Law Ω) (X : Ω → S) (P : Kernel S) (b d : S) :
    covariance (extendLaw p X P) (fun x => delta x.2 b) (fun x => delta x.2 d) =
      delta b d * nextMass (marginal p X) P b -
        nextMass (marginal p X) P b * nextMass (marginal p X) P d := by
  rw [indicator_covariance, extend_marginal, extend_marginal]

end
end JointSupport
