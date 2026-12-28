module
public import BlobLikelihood.Defs

@[expose] public section
namespace BlobLikelihood

def Ordered (f : Message) : Prop :=
  0 < f 3 ∧ f 3 ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0

def Sharp (f : Message) : Prop := Ordered f ∧ f 1 < f 0

def transferPlan : (t : Scaffold) → Plan t
  | .bud => true
  | .fork l r => (transferPlan l, transferPlan r)

end BlobLikelihood
