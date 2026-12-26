import ErasureBasin.ChallengeDefs.Erasure

noncomputable section
open scoped BigOperators

namespace ErasureBasin

variable {I X : Type*} [Fintype I] [Fintype X]

def TreeObs (X : Type*) (b : ℕ) : ℕ → Type _
  | 0 => X
  | n+1 => PowerObs (TreeObs X b n) b

instance treeObsFintype (X : Type*) [Fintype X] (b : ℕ) :
    (n : ℕ) → Fintype (TreeObs X b n)
  | 0 => inferInstanceAs (Fintype X)
  | n+1 => @powerObsFintype (TreeObs X b n) (treeObsFintype X b n) b

/-- The actual finite broadcasting experiment: one Markov step on every child edge,
followed by conditionally independent child observations. -/
def treeExperiment {π : Prior I} (M : StationaryKernel π) (b : ℕ)
    (E : Experiment π X) : (n : ℕ) → Experiment π (TreeObs X b n)
  | 0 => E
  | n+1 => tensorPower (alongEdge M (treeExperiment M b E n)) b

end ErasureBasin
