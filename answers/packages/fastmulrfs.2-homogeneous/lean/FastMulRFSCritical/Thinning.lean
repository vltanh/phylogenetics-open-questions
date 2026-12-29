module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section

open scoped BigOperators
open Filter Topology

namespace FastMulRFSCritical

/-- Lemma 2, the generating function of retained endpoints. -/
theorem critical_thinning (L u x : ℝ)
    (hl : 0 ≤ L) (hu : 0 ≤ u) (hu' : u ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    endpointPGF L (1 - u + u * x) =
      1 - nonemptyMass L u +
        nonemptyMass L u * (1 - geometricRatio L u) * x /
          (1 - geometricRatio L u * x) := by
  have arg : 1 - u + u*x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (sub_nonneg.mpr hu') (mul_nonneg hu hx),
      by linarith [mul_le_of_le_one_right hu hx']⟩
  have h : 0 ≤ 1 - (1-u+u*x) := sub_nonneg.mpr arg.2
  have hd : 0 < 1 + L * (1 - (1-u+u*x)) := by positivity
  have eq : 1 - L*u/(1+L*u)*x = (1 + L * (1 - (1-u+u*x))) / (1+L*u) := by
    field_simp
    ring
  rw [endpointPGF, nonemptyMass, geometricRatio, eq]
  field_simp
  ring

private lemma multiplet_term (n : ℕ) (p q s : ℝ) (hp : 0 ≤ p)
    (hq : q ≤ 15 * (n : ℝ)^5 * s^6) :
    p*q ≤ 15*s^6*(p*(n : ℝ)^5) := by
  exact (mul_le_mul_of_nonneg_left hq hp).trans_eq (by ring)

/-- Lemma 3, the expectation form of the five-ancestor assignment bound.
The combinatorial union bound is the pointwise premise on conditional mass. -/
theorem complete_multiplet_bound (support : Finset ℕ) (mass conditional : ℕ → ℝ)
    (s : ℝ) (nonneg : ∀ n ∈ support, 0 ≤ mass n)
    (pointwise : ∀ n ∈ support, conditional n ≤ 15 * (n : ℝ) ^ (5 : ℕ) * s ^ (6 : ℕ)) :
    (∑ n ∈ support, mass n * conditional n) ≤
      15 * s ^ (6 : ℕ) * (∑ n ∈ support, mass n * (n : ℝ) ^ (5 : ℕ)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => multiplet_term n _ _ s (nonneg n hn) (pointwise n hn)

theorem complete_multiplet_series (mass conditional : ℕ → ℝ) (s M : ℝ)
    (nonneg : ∀ n, 0 ≤ mass n) (given : ∀ n, 0 ≤ conditional n)
    (pointwise : ∀ n, conditional n ≤ 15 * (n : ℝ)^5 * s^6)
    (moment : HasSum (fun n => mass n * (n : ℝ)^5) M) :
    ∃ q : ℝ, HasSum (fun n => mass n * conditional n) q ∧ q ≤ 15*s^6*M := by
  have upper := moment.mul_left (15*s^6)
  have hp (n : ℕ) := multiplet_term n _ _ s (nonneg n) (pointwise n)
  have hg : Summable (fun n => mass n * conditional n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (nonneg n) (given n)) hp upper.summable
  exact ⟨_,hg.hasSum,hasSum_le hp hg.hasSum upper⟩

/-- Theorem 1, deterministic final implication after a strong law supplies
convergence of the normalized score gap and a complete witness adds the rival. -/
theorem positive_score_transfer {Candidate : Type*}
    (truth rival : Candidate) (admissible : ℕ → Candidate → Prop)
    (score : ℕ → Candidate → ℝ) (selected : ℕ → Candidate) (gap : ℝ)
    (positive : 0 < gap)
    (scoreLimit : Tendsto (fun m => score m rival - score m truth) atTop (𝓝 gap))
    (rivalAvailable : ∀ᶠ m in atTop, admissible m rival)
    (optimal : ∀ m t, admissible m t → score m t ≤ score m (selected m)) :
    ∀ᶠ m in atTop, selected m ≠ truth := by
  filter_upwards [scoreLimit.eventually_const_lt positive, rivalAvailable] with m hm ha
  intro eq
  have h := optimal m rival ha
  rw [eq] at h
  exact (not_lt_of_ge h) (sub_pos.mp hm)

end FastMulRFSCritical
