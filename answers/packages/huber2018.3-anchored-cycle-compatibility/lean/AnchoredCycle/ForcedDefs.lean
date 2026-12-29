module

public import AnchoredCycle.WindowDefs

@[expose] public section

namespace AnchoredCycle.Window

variable {α : Type*} [LinearOrder α]

def candidates (U : Finset α) :=
  (U.powersetCard 4).biUnion fun p => (options p).toFinset

noncomputable def closure (U : Finset α) (F : Finset (Qnet α)) : Finset (Qnet α) := by
  classical
  exact (candidates U).filter (Forced U F)

def inferAll [Fintype α] (U : Finset α) (t : Search.Plan (Finset α))
    (F : Finset (Qnet α)) : Option (Finset (Qnet α)) :=
  if run t F then some ((candidates U).filter fun q => mandatory t F q) else none

end AnchoredCycle.Window
