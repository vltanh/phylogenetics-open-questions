module

public import StrictSupernetwork.RunDefs

@[expose] public section

namespace StrictSupernetwork

def coreQuartets : List (Split Taxon) :=
  let qs := [splitOf [0,3] [1,2],splitOf [0,2] [1,3],splitOf [0,1] [2,4],splitOf [0,1] [3,4]]
  qs ++ qs.map flip

def prefixP : List (Move Taxon) :=
  [⟨12,6,splitOf [0,3] [1,2],splitOf [0,1] [2,4],splitOf [0,3] [1,2,4],firstTarget⟩,
   ⟨10,6,splitOf [1,3] [0,2],firstTarget,splitOf [0,2,4] [1,3],firstTarget⟩,
   ⟨6,7,splitOf [2,4] [0,1,3],splitOf [3,4] [0,1],firstTarget,splitOf [0,1] [2,3,4]⟩]

def prefixQ : List (Move Taxon) :=
  [⟨12,7,splitOf [1,2] [0,3],splitOf [0,1] [3,4],splitOf [0,3,4] [1,2],secondTarget⟩,
   ⟨10,7,splitOf [0,2] [1,3],secondTarget,splitOf [0,2] [1,3,4],secondTarget⟩,
   ⟨6,7,splitOf [0,1] [2,4],secondTarget,splitOf [0,1] [2,3,4],secondTarget⟩]

instance containsDecidable {α : Type*} [DecidableEq α] (s : List (Split α)) (p : Split α) :
    Decidable (Contains s p) := by
  unfold Contains
  infer_instance

def singleChoice (s : List (Split Taxon)) (p q : Split Taxon) : Prop :=
  StrictOccurs «universe» profile s p ∧ ¬StrictOccurs «universe» profile s q

def orientedCuts : Finset (Split Taxon) :=
  «universe».powerset.image (fun A => (A,«universe» \ A))

end StrictSupernetwork
