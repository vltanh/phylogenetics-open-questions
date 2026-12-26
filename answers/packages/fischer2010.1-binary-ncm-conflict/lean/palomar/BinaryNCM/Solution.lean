import BinaryNCM.Main

namespace BinaryNCMChallenge
open BinaryNCM

theorem unique_mp (N : ℕ) (hN : 0 < N) :
    totalScore N mpTree = 5*N+1 ∧
      ∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T := by
  exact BinaryNCM.unique_mp N hN

theorem mp_likelihood_upper (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : AlignmentParams N) (last : EdgeParams)
    (hp : AdmissibleAlignment u p last) : likelihood mpTree p last ≤ upperValue N u := by
  exact BinaryNCM.mp_likelihood_upper N u hu0 hu p last hp

theorem mp_attainment (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) :
    AdmissibleAlignment u (mpParams N u) (mpLast u) ∧
      likelihood mpTree (mpParams N u) (mpLast u) = upperValue N u := by
  exact BinaryNCM.mp_attainment N u hu0

theorem witness_likelihood (N : ℕ) (u : ℝ) :
    likelihood witnessTree (witnessParams N u) (witnessLast u) = witnessValue N u := by
  exact BinaryNCM.witness_likelihood N u

theorem ratio_identity (N : ℕ) (u : ℝ) :
    witnessValue N u = upperValue N u * ratio N u := by
  exact BinaryNCM.ratio_identity N u

theorem uniform_conflict (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1/2)
    (hc : 1 < 2*(1-u)^2) :
    ∃ N : ℕ, 0 < N ∧
      (∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T) ∧
      AdmissibleAlignment u (witnessParams N u) (witnessLast u) ∧
      (∀ (p : AlignmentParams N) (last : EdgeParams), AdmissibleAlignment u p last →
        likelihood mpTree p last <
          likelihood witnessTree (witnessParams N u) (witnessLast u)) := by
  exact BinaryNCM.uniform_conflict u hu0 hu hc

theorem seven_site_conflict :
    (∀ T : Topology, T ≠ mpTree → totalScore 2 mpTree < totalScore 2 T) ∧
    AdmissibleAlignment (1/8) (witnessParams 2 (1/8)) (witnessLast (1/8)) ∧
    (∀ (p : AlignmentParams 2) (last : EdgeParams), AdmissibleAlignment (1/8) p last →
      likelihood mpTree p last <
        likelihood witnessTree (witnessParams 2 (1/8)) (witnessLast (1/8))) := by
  exact BinaryNCM.seven_site_conflict

theorem seven_site_values :
    totalScore 2 mpTree = 11 ∧ totalScore 2 witnessTree = 12 ∧
    upperValue 2 (1/8) = 1/1099511627776 ∧
    witnessValue 2 (1/8) = 282475249/295147905179352825856 ∧
    ratio 2 (1/8) = 282475249/268435456 := by
  exact BinaryNCM.seven_site_values

end BinaryNCMChallenge
