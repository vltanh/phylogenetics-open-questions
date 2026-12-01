module
public import FastMulRFS.Defs

@[expose] public section

/-! Pure definitions for the seven-taxon birth--death counterexample.
The finite genealogy enumeration is the ordinary backward pair-merger
description of the Yule--Harding--Kingman topology law. -/

namespace FastMulRFS.Counterexample
open scoped BigOperators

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

noncomputable section

def thinningDen (a u : ℝ) : ℝ := a + (1-a)*u
def thinningPositive (a u : ℝ) : ℝ := u / thinningDen a u
def thinningRatio (a u : ℝ) : ℝ := (1-a)*u / thinningDen a u
def thinningZero (a u : ℝ) : ℝ := a*(1-u) / thinningDen a u
def thinningMass (a u : ℝ) (k : ℕ) : ℝ :=
  thinningPositive a u * (1-thinningRatio a u) * thinningRatio a u ^ k

/-- P(N=j+1)=a(1-a)^j is the classical pure-birth endpoint law. -/
def geometricPGF (a x : ℝ) : ℝ := a*x / (1-(1-a)*x)

def exactlyOne (s : ℝ) : ℝ := 6*s*(1-s)^5
def multipleSpecies (s : ℝ) : ℝ := 1-(1-s)^6-exactlyOne s
def defectProbability (a s g : ℝ) : ℝ :=
  1-(1-g)*geometricPGF a (1-multipleSpecies s)
def birthParameter (C : ℝ) : ℝ := 1/C^5
def leafSurvival (C : ℝ) : ℝ := 1/C^6
def outgroupSurvival (C : ℝ) : ℝ := 1/C^7
def rivalWitnessLower (C : ℝ) : ℝ :=
  birthParameter C*(1-birthParameter C)^5 *
    (leafSurvival C)^6*(1-leafSurvival C)^30*outgroupSurvival C *
    ((rivalCount : ℝ)/yuleSix.length)

def idealLower (t r : ℝ) : ℝ := t*r^5*(1-973*r)/972
def explicitGap (C : ℝ) : ℝ := (128*(C-5838)-31104)/(972*C^7)
def adverseUpper (C : ℝ) : ℝ := 1296/C^4+16/C^7
def retainedAdverseUpper (C : ℝ) : ℝ := 324/C^3+4/C^6

/-- Literal restriction and nontrivial overlap-free splits of a compressed
observation. The second conjunct discards only candidate-independent trivial
RF contributions. -/
def ValidAt (o : Observation Split) (R : Finset Taxon) : Prop :=
  o.project = projectSplit R ∧ ∀ s ∈ o.splits, internal s

noncomputable def sliceScore {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (P : Ω → Prop) (obs : Ω → Observation Split)
    (A : Finset Split) : ℝ :=
  ∑ x, μ.mass x * indicator (P x) * (score A (obs x) : ℝ)

noncomputable def sliceMarginal {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (P : Ω → Prop) (obs : Ω → Observation Split)
    (s : Split) : ℝ :=
  eventMass μ (fun x => P x ∧ s ∈ (obs x).splits)

noncomputable def scoreCategory (o : Observation Split) : Outcome :=
  if scoreDifference o = 1 then .good
  else if scoreDifference o = -1 then .bad else .neutral

/-- Explicit finite pushforward contract for the classical birth--death
construction. Its event and split marginals are derived in the manuscript
from pure-birth thinning, independent terminal deaths, and the cited YHK
sampling/exchangeability theorem. No positive score drift is assumed.

The three buckets are: at most six retained singleton copies with fewer
than six distinct species; exactly six copies with six distinct species;
and at least seven singleton copies. -/
structure SingletonYHKContract {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (actual ideal : Ω → Observation Split)
    (present : Ω → Finset Taxon) (bucket : Ω → Fin 3)
    (bad : Ω → Prop) (C : ℝ) : Prop where
  outside : ∀ x, ¬ bad x → actual x = ideal x
  partial_small : ∀ x, bucket x = 0 → present x ⊆ ingroup ∧ (present x).card ≤ 5
  partial_valid : ∀ x, bucket x = 0 → ValidAt (ideal x) (present x)
  pair_marginals : ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 → ∃ κ : ℝ,
    ∀ s, s ∈ restricted trueSplits R ∪ restricted rivalSplits R →
      sliceMarginal μ (fun x => bucket x = 0 ∧ present x = R) ideal s = κ
  six_valid : ∀ x, bucket x = 1 → ValidAt (ideal x) ingroup
  six_two : sliceMarginal μ (fun x => bucket x = 1) ideal splitTwo =
    thinningMass (birthParameter C) (exactlyOne (leafSurvival C)) 5 *
      ((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitTwo false : ℝ)/yuleSix.length)
  six_three : sliceMarginal μ (fun x => bucket x = 1) ideal splitThree =
    thinningMass (birthParameter C) (exactlyOne (leafSurvival C)) 5 *
      ((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitThree false : ℝ)/yuleSix.length)
  tail : eventMass μ (fun x => bucket x = 2) =
    thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) *
      thinningRatio (birthParameter C) (exactlyOne (leafSurvival C))^6
  defect : eventMass μ bad =
    defectProbability (birthParameter C) (leafSurvival C) (outgroupSurvival C)
  rival_witness : rivalWitnessLower C ≤
    eventMass μ (fun x => FullWitness rivalSplits (actual x))
  four_copy_cover : ∃ large : Ω → Prop,
    eventMass μ large =
      thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) *
        thinningRatio (birthParameter C) (exactlyOne (leafSurvival C))^3 ∧
    ∀ x, ¬ large x → (ideal x).splits = ∅

end

end FastMulRFS.Counterexample
