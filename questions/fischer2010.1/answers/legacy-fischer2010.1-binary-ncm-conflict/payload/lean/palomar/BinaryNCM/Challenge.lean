import BinaryNCM.Defs

namespace BinaryNCMChallenge
open BinaryNCM

theorem unique_mp (N : ℕ) (hN : 0 < N) :
    totalScore N mpTree = 5*N+1 ∧
      ∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T := by
  sorry

theorem mp_likelihood_upper (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : AlignmentParams N) (last : EdgeParams)
    (hp : AdmissibleAlignment u p last) : likelihood mpTree p last ≤ upperValue N u := by
  sorry

theorem mp_attainment (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) :
    AdmissibleAlignment u (mpParams N u) (mpLast u) ∧
      likelihood mpTree (mpParams N u) (mpLast u) = upperValue N u := by
  sorry

theorem witness_likelihood (N : ℕ) (u : ℝ) :
    likelihood witnessTree (witnessParams N u) (witnessLast u) = witnessValue N u := by
  sorry

theorem ratio_identity (N : ℕ) (u : ℝ) :
    witnessValue N u = upperValue N u * ratio N u := by
  sorry

theorem uniform_conflict (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1/2)
    (hc : 1 < 2*(1-u)^2) :
    ∃ N : ℕ, 0 < N ∧
      (∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T) ∧
      AdmissibleAlignment u (witnessParams N u) (witnessLast u) ∧
      (∀ (p : AlignmentParams N) (last : EdgeParams), AdmissibleAlignment u p last →
        likelihood mpTree p last <
          likelihood witnessTree (witnessParams N u) (witnessLast u)) := by
  sorry

theorem seven_site_conflict :
    (∀ T : Topology, T ≠ mpTree → totalScore 2 mpTree < totalScore 2 T) ∧
    AdmissibleAlignment (1/8) (witnessParams 2 (1/8)) (witnessLast (1/8)) ∧
    (∀ (p : AlignmentParams 2) (last : EdgeParams), AdmissibleAlignment (1/8) p last →
      likelihood mpTree p last <
        likelihood witnessTree (witnessParams 2 (1/8)) (witnessLast (1/8))) := by
  sorry

theorem seven_site_values :
    totalScore 2 mpTree = 11 ∧ totalScore 2 witnessTree = 12 ∧
    upperValue 2 (1/8) = 1/1099511627776 ∧
    witnessValue 2 (1/8) = 282475249/295147905179352825856 ∧
    ratio 2 (1/8) = 282475249/268435456 := by
  sorry

end BinaryNCMChallenge
