module
public import FastMulRFSCritical.Defs

@[expose] public section
namespace FastMulRFSCritical

variable {β : Type*} [DecidableEq β]

structure Observation (β : Type*) [DecidableEq β] where
  project : β → β
  splits : Finset β

def score (A : Finset β) (o : Observation β) : ℕ :=
  ((A.image o.project) ∩ o.splits).card

inductive GeneTree (α : Type*) where
  | leaf : α → GeneTree α
  | fork : GeneTree α → GeneTree α → GeneTree α
  deriving DecidableEq

namespace GeneTree

def leaves {α : Type*} : GeneTree α → Multiset α
  | .leaf a => {a}
  | .fork l r => leaves l + leaves r

def clades {α : Type*} : GeneTree α → List (Multiset α)
  | .leaf _ => []
  | .fork l r => leaves l :: leaves r :: (clades l ++ clades r)

def splits {α : Type*} [DecidableEq α] (t : GeneTree α) : Finset (Finset (Finset α)) :=
  ((clades t).filterMap fun c =>
    let A := c.toFinset
    let B := (leaves t - c).toFinset
    if Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card then some ({A,B} : Finset (Finset α)) else none).toFinset

end GeneTree

abbrev Taxon := Fin 7
abbrev Split := Finset (Finset Taxon)

def ingroup : Finset Taxon := {0,1,2,3,4,5}

def trueIngroup : GeneTree Taxon :=
  .fork (.leaf 0) (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.fork (.leaf 4) (.leaf 5)))))

def rivalIngroup : GeneTree Taxon :=
  .fork (.leaf 0) (.fork (.leaf 1) (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 4) (.leaf 5))))

def trueTree : GeneTree Taxon := .fork (.leaf 6) trueIngroup
def rivalTree : GeneTree Taxon := .fork (.leaf 6) rivalIngroup
def trueSplits : Finset Split := trueTree.splits
def rivalSplits : Finset Split := rivalTree.splits

def projectSplit (R : Finset Taxon) (s : Split) : Split := s.image (fun A => A ∩ R)
def internal (s : Split) : Prop := s.card = 2 ∧ ∀ A ∈ s, 2 ≤ A.card

instance internalDecidable (s : Split) : Decidable (internal s) := by
  unfold internal
  infer_instance

def restricted (A : Finset Split) (R : Finset Taxon) : Finset Split :=
  (A.image (projectSplit R)).filter internal

def hasPair (s : Split) : Prop := ∃ A ∈ s, A.card = 2

def scoreDifference (o : Observation Split) : ℤ :=
  (score rivalSplits o : ℤ) - score trueSplits o

def splitTwo : Split := {{2,3},{0,1,4,5}}
def splitThree : Split := {{3,4,5},{0,1,2}}
def cladeTwo : Split := {{2,3},{0,1,4,5,6}}
def cladeThree : Split := {{3,4,5},{0,1,2,6}}

def mergePair (xs : List (GeneTree Taxon)) (i j : ℕ) : List (GeneTree Taxon) :=
  .fork (xs.getD i (.leaf 0)) (xs.getD j (.leaf 0)) ::
    ((xs.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst)

def mergerTrees : ℕ → List (GeneTree Taxon) → List (GeneTree Taxon)
  | 0, xs => [xs.headD (.leaf 0)]
  | k+1, xs => (List.range xs.length).flatMap (fun i =>
      ((List.range xs.length).filter (fun j => i < j)).flatMap (fun j =>
        mergerTrees k (mergePair xs i j)))

def yuleSix : List (GeneTree Taxon) :=
  mergerTrees 5 [.leaf 0,.leaf 1,.leaf 2,.leaf 3,.leaf 4,.leaf 5]

def sixCount (s : Split) (withOutgroup : Bool) : ℕ :=
  (yuleSix.filter (fun t => s ∈ (if withOutgroup then GeneTree.fork (.leaf 6) t else t).splits)).length

def rivalCount : ℕ :=
  (yuleSix.filter (fun t => (GeneTree.fork (.leaf 6) t).splits = rivalSplits)).length

def trueCount : ℕ :=
  (yuleSix.filter (fun t => (GeneTree.fork (.leaf 6) t).splits = trueSplits)).length

end FastMulRFSCritical
