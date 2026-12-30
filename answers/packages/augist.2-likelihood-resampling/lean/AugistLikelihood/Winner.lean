module

public import AugistLikelihood.Convolution

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace AugistLikelihood

variable {C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] [Fintype T]

/-- `lem:reported` The additional feasibility outcome completes the conditional law. -/
theorem reportedMass (label : C → T) (a : C → ℝ) :
    (∀ r, 0 ≤ reported label a r) ∧ (∑ r, reported label a r) = 1 := by
  constructor
  · intro r
    cases r <;> simp only [reported, tieWeight] <;> split_ifs <;> positivity
  rw [Fintype.sum_option]
  by_cases h : 0 < scorePeak a
  · simp [reported, h, topologyTieMass label a h]
  simp [reported, h]

variable {G : Type*} [Fintype G]

omit [Fintype T] in
/-- `thm:decision` The compact algorithm recovers every tie-adjusted topology frequency and zero mass. -/
theorem winnerLaw (label : C → T) (ls : List (Locus C G)) (r : Option T) :
    expectRows (compact ls) (fun a => reported label a r) =
    rawDraw ls (fun a => reported label a r) := by
  rw [replicateLaw]
  refine raw_congr _ _ _ fun a ha => ?_
  obtain ⟨hp,hw⟩ := scaleWinners label a ha
  cases r <;> simp [reported, hp, tieWeight, hw]

/-- `thm:unit` The unconditional winner law is a probability law. -/
theorem winnerMass (label : C → T) (ls : List (Locus C G)) :
    (∀ r, 0 ≤ rawDraw ls (fun a => reported label a r)) ∧
    (∑ r, rawDraw ls (fun a => reported label a r)) = 1 := by
  constructor
  · exact fun r => raw_nonneg _ _ fun a => (reportedMass label a).1 r
  simp_rw [← winnerLaw label ls, expectRows]
  rw [sum_comm]
  simp_rw [← mul_sum, (reportedMass label _).2, mul_one]
  exact (replicateMass ls).1

/-- `thm:majority` Events with disjoint sets of outcomes cannot both have strict majority. -/
theorem majorityCompatible {U : Type*} [Fintype U]
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : (∑ u, p u) = 1)
    (a b : Finset U) (hd : Disjoint a b)
    (ha : 1/2 < ∑ u ∈ a, p u) : (∑ u ∈ b, p u) ≤ 1/2 := by
  classical
  have hu : (∑ u ∈ a ∪ b, p u) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hp u)).trans hs.le
  rw [sum_union hd] at hu
  linarith

/-- `lem:bayes` Interim-prior reweighting with shared conditional data likelihoods. -/
theorem interimIdentity {I : Type*} [Fintype I] (prior target likelihood : I → ℝ) (z : ℝ)
    (hz : z ≠ 0) (hs : ∀ i, prior i = 0 → target i = 0) :
    (∑ i, target i * likelihood i) =
    z * ∑ i, (prior i * likelihood i / z) * (target i / prior i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : prior i = 0
  · simp [hp,hs i hp]
  field_simp

end AugistLikelihood
