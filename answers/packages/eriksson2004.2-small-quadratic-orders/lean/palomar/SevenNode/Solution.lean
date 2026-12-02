module

public import SevenNode.Proof

@[expose] public section

namespace SevenNodeChallenge

open SevenNode

theorem support_certificate (shape : Shape) : SupportCertificate shape := by
  exact SevenNode.support_certificate shape

theorem seven_node_basis (shape : Shape) :
    ReducedBasis shape ∧
      (RuleLeads shape 1).ncard = linearCount shape ∧
      (RuleLeads shape 2).ncard = quadraticCount shape := by
  exact SevenNode.seven_node_basis shape

theorem larger_fiber :
    largerFiber = {(C, A, A), (B, B, B)} := by
  exact SevenNode.larger_fiber

theorem larger_no_quadratic_basis :
    ¬ ∃ G : Set LargerPoly, G ⊆ degreeAtMostTwo ∧ Ideal.span G = largerIdeal := by
  exact SevenNode.larger_no_quadratic_basis

end SevenNodeChallenge
