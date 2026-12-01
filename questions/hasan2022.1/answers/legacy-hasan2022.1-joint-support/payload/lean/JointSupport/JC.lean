module

public import JointSupport.Replicates

@[expose] public section

namespace JointSupport
open scoped BigOperators
noncomputable section

/-- Proposition 9(a): the JC transition kernel is a genuine stochastic matrix. -/
theorem jc_stochastic (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ a b, 0 ≤ jc u a b) ∧ (∀ a, ∑ b, jc u a b = 1) := by
  constructor
  · intro a b
    unfold jc delta
    split_ifs <;> nlinarith
  · intro a
    fin_cases a <;> norm_num [jc, delta, Fin.sum_univ_succ] <;> ring

/-- Proposition 9(b): contraction of a path multiplies its fidelities. -/
theorem jc_semigroup (u v : ℝ) (a b : Fin 4) :
    (∑ c, jc u a c * jc v c b) = jc (u*v) a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [jc, delta, Fin.sum_univ_succ] <;> ring

/-- Proposition 9(c): the actual three-edge joint nucleotide law is normalized. -/
theorem jc_triple_total (u v w : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, jcTripleMass u v w a b c) = 1 := by
  norm_num [jcTripleMass, jc, delta, Fin.sum_univ_succ]
  ring

/-- Proposition 9(d): exact finite-source shared-query covariance; classical JC identity. -/
theorem jc_triplet_covariance (u v w : ℝ) :
    jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w =
      3 * v * w * (1-u) * (1+3*u) / 16 := by
  norm_num [jcTripleCross, jcTripleMeanI, jcTripleMeanJ, jcTripleMass, jcMismatch,
    jc, delta, Fin.sum_univ_succ]
  ring

/-- Proposition 9(e): the classical Bulmer correction after first-order JC scaling.
Here u is the shared-path fidelity, so u=exp(-4a/3) for shared length a. -/
theorem jc_scaled_covariance (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (jcTripleCross u v w - jcTripleMeanI u v w * jcTripleMeanJ u v w) /
      ((u*v) * (u*w)) = 3 / 16 * (1/u^2 + 2/u - 3) := by
  rw [jc_triplet_covariance]
  field_simp [hu, hv, hw]
  <;> ring

/-- Proposition 10: the two mixed mismatch means. -/
theorem jc_rate_mixture_means :
    (jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9))/2 = 15/32 ∧
    (jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9))/2 = 7/12 := by
  norm_num [jcTripleMeanI, jcTripleMeanJ, jcTripleMass, jcMismatch, jc, delta,
    Fin.sum_univ_succ]

/-- Proposition 10: two equally likely rate classes give positive covariance even
when the paths leave the query on distinct edges. The second rate is twice the first. -/
theorem jc_rate_mixture_obstruction :
    (jcTripleCross 1 (1/2) (1/3) + jcTripleCross 1 (1/4) (1/9)) / 2 -
      ((jcTripleMeanI 1 (1/2) (1/3) + jcTripleMeanI 1 (1/4) (1/9)) / 2) *
      ((jcTripleMeanJ 1 (1/2) (1/3) + jcTripleMeanJ 1 (1/4) (1/9)) / 2) = 1/128 := by
  norm_num [jcTripleCross, jcTripleMeanI, jcTripleMeanJ, jcTripleMass, jcMismatch,
    jc, delta, Fin.sum_univ_succ]

end
end JointSupport
