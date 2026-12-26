module
public import Mathlib

/-! Genealogies, STRIDE calls and Quintet Rooting scores. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace StrideConsistency

inductive Tree (α : Type*) where
  | tip : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree
variable {α : Type*} [DecidableEq α]

def taxa : Tree α → Finset α
  | .tip a => {a}
  | .fork l r => l.taxa ∪ r.taxa

def clades : Tree α → Finset (Finset α)
  | .tip a => {{a}}
  | .fork l r => insert (l.taxa ∪ r.taxa) (l.clades ∪ r.clades)

def Valid : Tree α → Prop
  | .tip _ => True
  | .fork l r => l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa

def blocks (s : Tree α) : Finset (Finset α) :=
  insert s.taxa (s.clades ∪ s.clades.image (fun C => s.taxa \ C))

def childTaxa : Tree α → List (Finset α)
  | .tip a => [{a}]
  | .fork l r => [l.taxa, r.taxa]

def frontier : Tree α → List (Finset α)
  | .tip a => [{a}]
  | .fork l r => l.childTaxa ++ r.childTaxa

def tips : Tree α → ℕ
  | .tip _ => 1
  | .fork l r => l.tips + r.tips

def innerNodes : Tree α → ℕ
  | .tip _ => 0
  | .fork l r => l.innerNodes + r.innerNodes + 1

end Tree

inductive TimedTree where
  | tip : ℝ → TimedTree
  | fork : ℝ → TimedTree → TimedTree → TimedTree

namespace TimedTree

def tips : TimedTree → ℕ
  | .tip _ => 1
  | .fork _ l r => l.tips + r.tips

def length : TimedTree → ℝ
  | .tip t => t
  | .fork t l r => t + l.length + r.length

def height : TimedTree → ℝ
  | .tip t => t
  | .fork t l r => t + max l.height r.height

def Nonnegative : TimedTree → Prop
  | .tip t => 0 ≤ t
  | .fork t l r => 0 ≤ t ∧ l.Nonnegative ∧ r.Nonnegative

end TimedTree

variable {α : Type*} [DecidableEq α]

/-- A literal genealogy obtained by speciations and any finite number of duplications,
    without losses. Repeated tip labels are different gene copies of the same species. -/
inductive NoLoss : Tree α → Tree α → Prop where
  | tip (a : α) : NoLoss (.tip a) (.tip a)
  | speciate {s₁ s₂ g₁ g₂} : NoLoss s₁ g₁ → NoLoss s₂ g₂ →
      NoLoss (.fork s₁ s₂) (.fork g₁ g₂)
  | duplicate {s g₁ g₂} : NoLoss s g₁ → NoLoss s g₂ →
      NoLoss s (.fork g₁ g₂)

/-- The parent-directed component before/after an ancestral duplication. -/
def Outside (U C O : Finset α) : Prop := O = U \ C ∨ O = U

/-- Cardinality-minimal species-tree block containing the observed species set.
    This allows all ties, as does the inspected STRIDE implementation. -/
def MinimumBlock (blocks : Finset (Finset α)) (observed B : Finset α) : Prop :=
  B ∈ blocks ∧ observed ⊆ B ∧
    ∀ C ∈ blocks, observed ⊆ C → B.card ≤ C.card

/-- A necessary condition for every nonterminal STRIDE duplication call.
    Singleton calls have zero conflict cost. -/
def PairCall (blocks : Finset (Finset α)) (U X Y B : Finset α) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ B ≠ U ∧
    MinimumBlock blocks X B ∧ MinimumBlock blocks Y B

def LocalCall (blocks : Finset (Finset α)) (U O X Y B : Finset α) : Prop :=
  PairCall blocks U X Y B ∨ PairCall blocks U X O B ∨
    PairCall blocks U Y O B

def HitsFrontier (expected observed : Tree α) : Prop :=
  ∀ C ∈ expected.frontier, (C ∩ observed.taxa).Nonempty

def FirstSplitMatches : Tree α → Tree α → Prop
  | .tip a, g => g.taxa ⊆ {a}
  | .fork a b, .fork x y =>
      (x.taxa ⊆ a.taxa ∧ y.taxa ⊆ b.taxa) ∨
      (x.taxa ⊆ b.taxa ∧ y.taxa ⊆ a.taxa)
  | .fork _ _, .tip _ => False

/-- The nonterminal local test requires a common minimum block, expected grandchild
    occupancy, and the matching child split in both duplicate subtrees. -/
def StrongPairCall (blocks : Finset (Finset α)) (U : Finset α)
    (expected x y : Tree α) : Prop :=
  1 < x.taxa.card ∧ 1 < y.taxa.card ∧
    PairCall blocks U x.taxa y.taxa expected.taxa ∧
    HitsFrontier expected x ∧ HitsFrontier expected y ∧
    FirstSplitMatches expected x ∧ FirstSplitMatches expected y

/-- All possible local calls on the literal genealogy, with the outside component
    propagated through every edge. Suppressing the degree-two root adds no call. -/
inductive Detected (blocks : Finset (Finset α)) (U : Finset α) :
    Finset α → Tree α → Finset α → Prop where
  | here {O l r B} : LocalCall blocks U O l.taxa r.taxa B →
      Detected blocks U O (.fork l r) B
  | left {O l r B} : Detected blocks U (O ∪ r.taxa) l B →
      Detected blocks U O (.fork l r) B
  | right {O l r B} : Detected blocks U (O ∪ l.taxa) r B →
      Detected blocks U O (.fork l r) B

def BlocksCover (blocks : Finset (Finset α)) (U : Finset α) (s : Tree α) : Prop :=
  U ∈ blocks ∧ ∀ C ∈ s.clades, C ∈ blocks ∧ U \ C ∈ blocks

/-- The duplicated block intersects both sides of the proposed root edge. -/
def Straddles (U R C : Finset α) : Prop := ¬C ⊆ R ∧ ¬C ⊆ U \ R

instance (U R C : Finset α) : Decidable (Straddles U R C) := by
  unfold Straddles
  infer_instance

def score (U R : Finset α) : List (Finset α) → ℕ
  | [] => 0
  | C :: cs => (if Straddles U R C then 1 else 0) + score U R cs

def SameRoot (U A R : Finset α) : Prop := R = A ∨ R = U \ A

def RootSplit (U R : Finset α) : Prop := R.Nonempty ∧ R ⊆ U ∧ R ≠ U

def SoundCalls (s : Tree α) (calls : List (Finset α)) : Prop :=
  ∀ C ∈ calls, C ∈ s.clades ∧ C ≠ s.taxa

def RootWitnesses (A B : Finset α) (calls : List (Finset α)) : Prop :=
  (1 < A.card → A ∈ calls) ∧ (1 < B.card → B ∈ calls)

/-- A compact description of the scalar quantities in the positive-loss bound. -/
noncomputable def secondMomentBound (n Λ H : ℝ) : ℝ := n^2 * (2 * Real.exp (2*Λ*H) - Real.exp (Λ*H))

def countConstant (n : ℝ) : ℝ := 12*n

noncomputable def witnessBound (b Λ ρ L : ℝ) : ℝ := b * Real.exp (-2*(Λ+ρ)*L)

noncomputable def lossBudget (n Λ ρ H : ℝ) : ℝ :=
  countConstant n * ρ * H * secondMomentBound n Λ H

noncomputable def margin (n b Λ ρ H L : ℝ) : ℝ :=
  witnessBound b Λ ρ L - lossBudget n Λ ρ H

noncomputable def lossRadius (n b Λ H L : ℝ) : ℝ :=
  min Λ (b * Real.exp (-4*Λ*L) /
    (2 * countConstant n * H * secondMomentBound n Λ H))

/-- Canonical caterpillar, balanced and pseudo-caterpillar ADR classes.
    The coordinates are zero-based in Table 5 order. -/
def qrClasses (s : Fin 3) : List (List (Fin 15)) :=
  if s = 0 then [[0],[1],[2],[3,12],[4,11],[5,8],[6,7,9,10,13,14]]
  else if s = 1 then [[0],[1,2],[3,12],[4,5,8,11],[6,7,9,10,13,14]]
  else [[0],[1,2],[3,12],[7,10],[4,5,6,8,9,11,13,14]]

def qrArrows (s : Fin 3) : List (ℕ × ℕ) :=
  if s = 0 then [(0,1),(0,3),(1,4),(3,4),(4,6),(2,1),(2,5),(5,4)]
  else if s = 1 then [(0,1),(0,2),(1,3),(2,3),(3,4)]
  else [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4)]

abbrev QRPair := Fin 15 × Fin 15

/-- Each pair charges a positive excess of the second entry over the first.
    Both orientations within a class give the absolute difference. -/
def qrPairs (s : Fin 3) : List QRPair :=
  let c := qrClasses s
  c.flatMap (fun b => b.product b) ++
    (qrArrows s).flatMap (fun e => (c.getD e.1 []).product (c.getD e.2 []))

/-- The unique label outside the cherries, in alphabetical order from zero. -/
def qrMiddle (i : Fin 15) : Fin 5 :=
  [2,3,4,1,3,4,1,2,4,1,2,3,0,0,0].getD i.val 0

/-- Units of 1/90. Profiles 0 to 4 specify the singleton label.
    Profile 5 has a forced de cherry with exchangeable abc. Profile 6 is uniform. -/
def qrUnits (p : Fin 7) (i : Fin 15) : ℕ :=
  if p = 6 then 6
  else if p = 5 then (if i = 0 ∨ i = 3 ∨ i = 12 then 30 else 0)
  else if (qrMiddle i).val = p.val then 10 else 5

def qrTrue (s : Fin 3) (p : Fin 7) : Prop :=
  p = 6 ∨ (s = 0 ∧ p = 4) ∨ (s = 1 ∧ p = 5) ∨ (s = 2 ∧ p = 2)

def qrWrong (s : Fin 3) (p : Fin 7) : Prop :=
  p.val < 5 ∧ ¬ qrTrue s p

def qrWeights (s : Fin 3) (w : QRPair → ℝ) : Prop :=
  ∀ z ∈ qrPairs s, 1/8 ≤ w z ∧ w z ≤ 2

noncomputable def qrCost (s : Fin 3) (w : QRPair → ℝ) (x : Fin 15 → ℝ) : ℝ :=
  ((qrPairs s).map fun z => w z * max 0 (x z.2 - x z.1)).sum

def qrNear (p : Fin 7) (A ε : ℝ) (x : Fin 15 → ℝ) : Prop :=
  ∀ i, |x i - A * qrUnits p i / 90| ≤ ε

noncomputable def qrMean {Ω : Type*} (X : Fin 15 → ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω) (i : Fin 15) : ℝ :=
  (∑ j ∈ Finset.range m, X i j ω) / (m : ℝ)

end StrideConsistency
-- END SHARED DEFINITIONS
