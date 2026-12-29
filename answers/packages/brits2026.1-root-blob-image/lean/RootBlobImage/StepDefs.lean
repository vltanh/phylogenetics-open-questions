module

public import RootBlobImage.Defs

@[expose] public section
namespace RootBlobImage

/-- Positive definite, stochastic and different from the identity.
A nontrivial character is allowed to have eigenvalue one. -/
structure NonidentityKernel (e : Channel) : Prop where
  x : 0 < e.x
  y : 0 < e.y
  z : 0 < e.z
  b : 0 ≤ p1 e
  c : 0 ≤ p2 e
  d : 0 ≤ p3 e
  off : 0 < p1 e + p2 e + p3 e

def StepBlob (n : Blob) : Prop :=
  NonidentityKernel n.outL ∧ NonidentityKernel n.outR ∧ NonidentityKernel (mul n.rootU n.rootV) ∧
  NonidentityKernel n.uL ∧ NonidentityKernel n.vL ∧ NonidentityKernel n.uR ∧ NonidentityKernel n.vR ∧
  0 < n.leftWeight ∧ n.leftWeight < 1 ∧ 0 < n.rightWeight ∧ n.rightWeight < 1

end RootBlobImage
