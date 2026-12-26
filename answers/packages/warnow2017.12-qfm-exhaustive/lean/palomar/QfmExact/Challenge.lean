module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace QfmExact

abbrev Side := Finset ℕ
abbrev Splits := Finset Side

/-- The ordered representation at the neighbour of a distinguished leaf. -/
inductive Rooted where
  | leaf (name : ℕ)
  | fork (left right : Rooted)
  deriving DecidableEq

def Rooted.leaves : Rooted → List ℕ
  | .leaf a => [a]
  | .fork left right => left.leaves ++ right.leaves

def Rooted.clades : Rooted → Splits
  | .leaf a => {{a}}
  | .fork left right => insert (left.leaves ++ right.leaves).toFinset
      (left.clades ∪ right.clades)

structure Tree where
  anchor : ℕ
  root : Rooted
  distinct : (anchor :: root.leaves).Nodup

def Tree.taxa (tree : Tree) : Side :=
  (tree.anchor :: tree.root.leaves).toFinset

def Tree.splits (tree : Tree) : Splits :=
  let clades := tree.root.clades
  clades ∪ clades.image (fun side => tree.taxa \ side)

/-- An unordered pair of pairs and its four-leaf support. -/
structure Quartet where
  support : Side
  pairs : Splits
  deriving DecidableEq

structure Input where
  taxa : Side
  quartets : List (Quartet × ℕ)

noncomputable def Input.ofTree (tree : Tree) (mass : ℕ → ℕ) : Input :=
  let quartets := (tree.taxa.powersetCard 4).toList.map fun support =>
    let pairs := (tree.splits.image (fun edge => edge ∩ support)).filter
      (fun side => side.card = 2)
    (⟨support, pairs⟩, support.prod mass)
  ⟨tree.taxa, quartets⟩

def Input.satisfied (input : Input) (side : Side) : ℕ :=
  ((input.quartets.filter fun record => decide ((side ∩ record.1.support) ∈ record.1.pairs)).map Prod.snd).sum

def Input.violated (input : Input) (side : Side) : ℕ :=
  ((input.quartets.filter fun record =>
    decide ((side ∩ record.1.support).card = 2) && !(decide ((side ∩ record.1.support) ∈ record.1.pairs))
    ).map Prod.snd).sum

def Input.score (input : Input) (side : Side) : ℤ :=
  (input.satisfied side : ℤ) - input.violated side

def Input.multiplicity (input : Input) (quartet : Quartet) : ℕ :=
  ((input.quartets.filter fun record => record.1 == quartet).map Prod.snd).sum

def Feasible (input : Input) (side : Side) : Prop :=
  side ⊆ input.taxa ∧ 2 ≤ side.card ∧ 2 ≤ (input.taxa \ side).card

def flip (side : Side) (taxon : ℕ) : Side :=
  if taxon ∈ side then side.erase taxon else insert taxon side

def after (start : Side) (moves : List ℕ) : Side :=
  moves.foldl flip start

def Eligible (input : Input) (side locked : Side) (taxon : ℕ) : Prop :=
  taxon ∈ input.taxa \ locked ∧ Feasible input (flip side taxon)

def RankLE (input : Input) (left right : Side) : Prop :=
  input.score left < input.score right ∨
    (input.score left = input.score right ∧ input.satisfied left ≤ input.satisfied right)

/-- A completed pass consists of eligible moves that maximize gain and then satisfied
multiplicity. A pass ends when no eligible free taxon remains. -/
def Pass (input : Input) (start : Side) (moves : List ℕ) : Prop :=
  Feasible input start ∧
  (∀ (i : ℕ) (hi : i < moves.length),
    let «prefix» := moves.take i
    let side := after start «prefix»
    let next := moves[i]
    Eligible input side «prefix».toFinset next ∧
      ∀ other, Eligible input side «prefix».toFinset other →
        RankLE input (flip side other) (flip side next)) ∧
  (∀ taxon, ¬ Eligible input (after start moves) moves.toFinset taxon)

def IsPrefixCut (start : Side) (moves : List ℕ) (cut : Side) : Prop :=
  ∃ i ≤ moves.length, cut = after start (moves.take i)

inductive Refines (input : Input) : Side → Side → Prop where
  | stop {start : Side} {moves : List ℕ}
      (pass : Pass input start moves)
      (noGain : ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ input.score start) :
      Refines input start start
  | improve {start best result : Side} {moves : List ℕ}
      (pass : Pass input start moves) (visited : IsPrefixCut start moves best)
      (gain : input.score start < input.score best)
      (maximal : ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ input.score best)
      (rest : Refines input best result) : Refines input start result

/-- The proof admits all feasible initial cuts for five or more taxa. On four taxa, the
single quartet in the input seeds the two sides, so the initial cut satisfies it. -/
def AdmissibleStart (input : Input) (start : Side) : Prop :=
  Feasible input start ∧ (input.taxa.card = 4 → 0 < input.satisfied start)

/-- Replace the unique outside member of a retained 3:1 quartet by the dummy. Keep all 4:0
quartets and discard the rest. The same topology can occur in several records. -/
def Input.restrict (input : Input) (side : Side) (outside : ℕ) : Input :=
  let rename := fun a => if a ∈ side then a else outside
  let project := fun (q : Quartet × ℕ) =>
    if (q.1.support \ side).card ≤ 1 then
      some (⟨q.1.support.image rename, q.1.pairs.image (fun pair => pair.image rename)⟩, q.2)
    else none
  ⟨insert outside side, input.quartets.filterMap project⟩

def childMass (taxa side : Side) (mass : ℕ → ℕ) (outside : ℕ) (taxon : ℕ) : ℕ :=
  if taxon = outside then (taxa \ side).sum mass else mass taxon

def lift (side other : Side) (outside : ℕ) (child : Splits) : Splits :=
  child.image (fun edge =>
    if outside ∈ edge then (edge ∩ side) ∪ other else edge ∩ side)

def star (taxa : Side) : Splits :=
  taxa.image (fun a => ({a} : Side)) ∪
    taxa.image (fun a => taxa.erase a)

/-- Divide, recurse on each projected multiset, and glue the child split families. -/
inductive Runs : Input → Splits → Prop where
  | base {input : Input} (atMostThree : input.taxa.card ≤ 3) :
      Runs input (star input.taxa)
  | divide {input : Input} {start left : Side} {leftDummy rightDummy : ℕ}
      {leftOutput rightOutput : Splits}
      (atLeastFour : 4 ≤ input.taxa.card)
      (init : AdmissibleStart input start) (fm : Refines input start left)
      (leftFresh : leftDummy ∈ input.taxa \ left) (rightFresh : rightDummy ∈ left)
      (leftRun : Runs (input.restrict left leftDummy) leftOutput)
      (rightRun : Runs (input.restrict (input.taxa \ left) rightDummy) rightOutput) :
      Runs input (lift left (input.taxa \ left) leftDummy leftOutput ∪
        lift (input.taxa \ left) left rightDummy rightOutput)

def PositiveMass (taxa : Side) (mass : ℕ → ℕ) : Prop :=
  ∀ taxon ∈ taxa, 0 < mass taxon

def TotalMass (taxa : Side) (mass : ℕ → ℕ) : ℕ :=
  taxa.sum mass

def caterpillar : Tree :=
  ⟨0, .fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.fork (.leaf 4) (.leaf 5)))),
    by decide⟩

end QfmExact
-- END SHARED DEFINITIONS

namespace QfmExactChallenge

open QfmExact

/-- Lemma 1. A nonedge cut cannot terminate a pass at the checked weighted bound. -/
theorem every_weighted_pass_improves (tree : Tree) (mass : ℕ → ℕ)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17)
    (size : 5 ≤ tree.taxa.card) (start : Side) (moves : List ℕ)
    (nonedge : start ∉ tree.splits) (pass : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut := by
  sorry

/-- Lemma 2. Contracting a true cut preserves the complete product multiplicities. -/
theorem restriction_has_product_multiplicities (tree : Tree) (mass : ℕ → ℕ)
    (side : Side) (outside : ℕ) (edge : side ∈ tree.splits)
    (feasible : Feasible (Input.ofTree tree mass) side) (fresh : outside ∈ tree.taxa \ side) :
    ∃ child : Tree, child.taxa = insert outside side ∧
      child.splits = (tree.splits.image (fun split => split ∩ insert outside side)).filter
        (fun split => split.Nonempty ∧ split ≠ insert outside side) ∧
      ∀ q, ((Input.ofTree tree mass).restrict side outside).multiplicity q =
        (Input.ofTree child (childMass tree.taxa side mass outside)).multiplicity q := by
  sorry

/-- Theorem 3. The output split system coincides with that of the input tree. -/
theorem bounded_qfm_recovers (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

/-- Example 4. Every eligible first transfer loses score, but all full passes
attain a true maximum at a balanced edge cut. -/
theorem caterpillar_pass_escapes :
    let input := Input.ofTree caterpillar (fun _ => 1)
    let start : Side := {0, 1, 4, 5}
    start ∉ caterpillar.splits ∧ input.score start = -2 ∧
    (∀ taxon, Eligible input start ∅ taxon →
      input.score (flip start taxon) = -3) ∧
    (∀ moves, Pass input start moves →
      (∃ cut, IsPrefixCut start moves cut ∧ input.score cut = 9) ∧
      ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ 9 ∧
        (input.score cut = 9 → cut ∈ caterpillar.splits ∧ cut.card = 3)) := by
  sorry

end QfmExactChallenge
