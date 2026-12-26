module
public import FastMulRFSCritical.Trees

@[expose] public noncomputable section

namespace FastMulRFSCritical.Five

abbrev Taxon := Fin 5
abbrev Split := Finset (Finset Taxon)

def ingroup : Finset Taxon := {0,1,2,3}

def trueTree : GeneTree Taxon :=
  .fork (.leaf 4) (.fork (.leaf 0) (.fork (.leaf 1) (.fork (.leaf 2) (.leaf 3))))

def rivalTree : GeneTree Taxon :=
  .fork (.leaf 4) (.fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.leaf 3)))

def trueSplits : Finset Split := trueTree.splits
def rivalSplits : Finset Split := rivalTree.splits

def projectSplit (R : Finset Taxon) (s : Split) : Split := s.image (fun A => A ∩ R)

def restricted (A : Finset Split) (R : Finset Taxon) : Finset Split :=
  (A.image (projectSplit R)).filter fun p => p.card = 2 ∧ ∀ a ∈ p, 2 ≤ a.card

def relabel (σ : Equiv.Perm Taxon) (s : Split) : Split :=
  s.image (fun a => a.image σ)

def scoreDifference (o : Observation Split) : ℤ :=
  (score rivalSplits o : ℤ) - score trueSplits o

def mergePair (xs : List (GeneTree Taxon)) (i j : ℕ) : List (GeneTree Taxon) :=
  .fork (xs.getD i (.leaf 0)) (xs.getD j (.leaf 0)) ::
    ((xs.zipIdx.filter (fun p => p.2 != i && p.2 != j)).map Prod.fst)

def mergerTrees : ℕ → List (GeneTree Taxon) → List (GeneTree Taxon)
  | 0, xs => [xs.headD (.leaf 0)]
  | k+1, xs => (List.range xs.length).flatMap (fun i =>
      ((List.range xs.length).filter (fun j => i < j)).flatMap (fun j =>
        mergerTrees k (mergePair xs i j)))

def yuleFour : List (GeneTree Taxon) :=
  mergerTrees 3 [.leaf 0,.leaf 1,.leaf 2,.leaf 3]

def splitCount (s : Split) : ℕ :=
  (yuleFour.filter fun t => s ∈ (GeneTree.fork (.leaf 4) t).splits).length

def treeCount (A : Finset Split) : ℕ :=
  (yuleFour.filter fun t => (GeneTree.fork (.leaf 4) t).splits = A).length

def retention (C : ℝ) : ℝ := 4 * pendantSurvival C * (1 - pendantSurvival C)^3

def drift (C : ℝ) : ℝ :=
  let s := pendantSurvival C
  let t := nonemptyMass (C^5) (retention C)
  let z := geometricRatio (C^5) (retention C)
  t*z^3*((1-z)/192-z) - 2*(9/C^20 + 6*s^2)

def rawAdverse (C h : ℝ) : ℝ :=
  let s := pendantSurvival C
  let t := nonemptyMass (C^5) (retention C)
  let z := geometricRatio (C^5) (retention C)
  12/C^20 + 9/C^20 + 6*s^2 + t*z^3 + h*t*z^2

end FastMulRFSCritical.Five
