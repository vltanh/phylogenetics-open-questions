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

/-- Total multiplicity on a support, with all resolutions pooled. -/
def ProductSupports (i : Input) (m : ℕ → ℕ) : Prop :=
  ∀ f : Side → ℕ, (i.quartets.map (fun p => p.2 * f p.1.support)).sum =
    ∑ W ∈ i.taxa.powersetCard 4, W.prod m * f W

/-- An arbitrary path of accepted cuts, with no edge or initialization requirement. -/
inductive Descends : Input → (ℕ → ℕ) → Prop where
  | root (t : Tree) : Descends (Input.ofTree t (fun _ => 1)) (fun _ => 1)
  | child {i : Input} {m : ℕ → ℕ} {B S : Side} {d : ℕ}
      (prior : Descends i m) (cut : Feasible i B) (fresh : d ∈ i.taxa \ B)
      (terminal : Refines i S B ∨ Refines i S (i.taxa \ B)) :
      Descends (i.restrict B d) (childMass i.taxa B m d)

/-- Necessary inequalities on a child input, using only the child's data. -/
def LastCutTest (i : Input) (m : ℕ → ℕ) : Prop :=
  ∃ d ∈ i.taxa, 2 ≤ m d ∧ ∀ x ∈ i.taxa.erase d,
    i.score {d,x} ≤ ((m x * (((i.taxa.erase d).erase x).sum m) * (m d).choose 2 : ℕ) : ℤ)

def caterpillar : Tree :=
  ⟨0, .fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.fork (.leaf 4) (.leaf 5)))),
    by decide⟩

/-- The choice rule at a vertex of the locked-set graph. -/
def Best (i : Input) (A L : Side) (x : ℕ) : Prop :=
  Eligible i A L x ∧ ∀ y, Eligible i A L y → RankLE i (flip A y) (flip A x)

/-- All maximal paths from a locked state exceed the score threshold within the budget.
A terminal state below or at the threshold fails the test. -/
def Screen (i : Input) (z : ℤ) (A L : Side) : ℕ → Prop
  | 0 => False
  | k+1 => (∃ x, Eligible i A L x) ∧
      ∀ x, Best i A L x → z < i.score (flip A x) ∨ Screen i z (flip A x) (insert x L) k

/-- Start the locked-set test at each feasible nonedge. -/
def Checked (t : Tree) (m : ℕ → ℕ) : Prop :=
  let i := Input.ofTree t m
  ∀ A, Feasible i A → A ∉ t.splits → Screen i (i.score A) A ∅ t.taxa.card

def ScreenBound (bound : ℕ) : Prop :=
  ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m → TotalMass t.taxa m ≤ bound →
    5 ≤ t.taxa.card → Checked t m

end QfmExact
-- END SHARED DEFINITIONS

namespace QfmExactChallenge

open QfmExact

theorem pass_screen_iff (i : Input) (A : Side) (feasible : Feasible i A) :
    Screen i (i.score A) A ∅ i.taxa.card ↔ ∀ moves, Pass i A moves →
      ∃ C, IsPrefixCut A moves C ∧ i.score A < i.score C := by
  sorry

theorem checked_improvement (tree : Tree) (mass : ℕ → ℕ) (checked : Checked tree mass)
    (start : Side) (moves : List ℕ) (nonedge : start ∉ tree.splits)
    (p : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut := by
  sorry

theorem restriction_has_product_multiplicities (tree : Tree) (mass : ℕ → ℕ)
    (side : Side) (outside : ℕ) (edge : side ∈ tree.splits)
    (feasible : Feasible (Input.ofTree tree mass) side) (fresh : outside ∈ tree.taxa \ side) :
    ∃ child : Tree, child.taxa = insert outside side ∧
      child.splits = (tree.splits.image (fun split => split ∩ insert outside side)).filter
        (fun split => split.Nonempty ∧ split ≠ insert outside side) ∧
      ∀ q, ((Input.ofTree tree mass).restrict side outside).multiplicity q =
        (Input.ofTree child (childMass tree.taxa side mass outside)).multiplicity q := by
  sorry

theorem glue_restrictions (tree : Tree) (side : Side) (p q : ℕ) (edge : side ∈ tree.splits)
    (hp : p ∈ tree.taxa \ side) (hq : q ∈ side) :
    let restrictTo (X : Side) := (tree.splits.image (fun split => split ∩ X)).filter
      (fun split => split.Nonempty ∧ split ≠ X)
    lift side (tree.taxa \ side) p (restrictTo (insert p side)) ∪
      lift (tree.taxa \ side) side q (restrictTo (insert q (tree.taxa \ side))) = tree.splits := by
  sorry

theorem local_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = TotalMass tree.taxa mass → t.taxa.card ≤ tree.taxa.card →
      5 ≤ t.taxa.card → Checked t m) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

theorem screened_recovery (bound : ℕ) (screen : ScreenBound bound)
    (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (small : TotalMass tree.taxa mass ≤ bound) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

theorem necessary_screen (tree : Tree) (mass : ℕ → ℕ) (size : 5 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (correct : ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits) :
    Checked tree mass := by
  sorry

theorem screen_characterizes_recovery (bound : ℕ) :
    ScreenBound bound ↔ ∀ tree : Tree, ∀ mass : ℕ → ℕ,
      3 ≤ tree.taxa.card → PositiveMass tree.taxa mass → TotalMass tree.taxa mass ≤ bound →
      Runs (Input.ofTree tree mass) tree.splits ∧
        ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

theorem five_gain (tree : Tree) (mass : ℕ → ℕ) (size : tree.taxa.card = 5)
    (positive : PositiveMass tree.taxa mass) (start : Side)
    (feasible : Feasible (Input.ofTree tree mass) start) (nonedge : start ∉ tree.splits) :
    ∃ x, Eligible (Input.ofTree tree mass) start ∅ x ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score (flip start x) := by
  sorry

theorem five_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (small : tree.taxa.card ≤ 5) (positive : PositiveMass tree.taxa mass) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

theorem six_screen (tree : Tree) (size : tree.taxa.card = 6) :
    Checked tree (fun _ => 1) := by
  sorry

theorem six_bound : ScreenBound 6 := by
  sorry

theorem six_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 6) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  sorry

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

theorem tree_supports (tree : Tree) (mass : ℕ → ℕ) :
    ProductSupports (Input.ofTree tree mass) mass := by
  sorry

theorem arbitrary_supports (input : Input) (m : ℕ → ℕ)
    (side : Side) (outside : ℕ) (sub : side ⊆ input.taxa) (fresh : outside ∉ side)
    (prod : ProductSupports input m) :
    ProductSupports (input.restrict side outside) (childMass input.taxa side m outside) := by
  sorry

theorem last_cut_obstruction (i : Input) (m : ℕ → ℕ) (path : Descends i m)
    (large : 4 ≤ i.taxa.card) (weighted : ∃ x ∈ i.taxa, m x ≠ 1) :
    LastCutTest i m := by
  sorry

theorem pruned_recovery (tree : Tree) (binary : 3 ≤ tree.taxa.card)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = tree.taxa.card → 6 ≤ t.taxa.card →
      ((∀ x ∈ t.taxa, m x = 1) ∨ LastCutTest (Input.ofTree t m) m) → Checked t m) :
    Runs (Input.ofTree tree (fun _ => 1)) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree (fun _ => 1)) out → out = tree.splits := by
  sorry

end QfmExactChallenge
