import ExpectedSubtrees.ChallengeDefs.Input
import ExpectedSubtrees.ChallengeDefs.Restriction

set_option autoImplicit false

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

def allTrueTree (n : Nat) : TargetTree n := canonical (fun _ => true)

end
end
end ExpectedSubtrees
