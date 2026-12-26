import Mathlib

-- BEGIN SHARED DEFINITIONS

/-! Canonical rooted-tree, score and quintet definitions. -/
noncomputable section

namespace UMDCBias

open scoped BigOperators Topology

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree
variable {α : Type*} [DecidableEq α]

def taxa : Tree α → Finset α
  | .leaf a => {a}
  | .node l r => l.taxa ∪ r.taxa

def clades : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node l r => insert (l.taxa ∪ r.taxa) (l.clades ∪ r.clades)

def tips : Tree α → ℕ
  | .leaf _ => 1
  | .node l r => l.tips + r.tips

def height : Tree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

def Valid : Tree α → Prop
  | .leaf _ => True
  | .node l r => l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa

instance validDecidable : (t : Tree α) → Decidable t.Valid
  | .leaf _ => isTrue trivial
  | .node l r =>
    letI := validDecidable l
    letI := validDecidable r
    inferInstanceAs (Decidable (l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa))

/-- Number of maximal all-C descendant components: the lineages leaving C. -/
def lineages (C : Finset α) : Tree α → ℕ
  | .leaf a => if a ∈ C then 1 else 0
  | .node l r => if l.taxa ∪ r.taxa ⊆ C then 1
      else lineages C l + lineages C r

/-- Rooted extra-lineage cost. The full-root term is zero on complete trees;
    singleton species edges also contribute zero. -/
def dc (g : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .node l r => dc g l + dc g r + (lineages (l.taxa ∪ r.taxa) g - 1)

/-- Literal root placements on the attachment edge of t and every edge inside t.
    The second argument is the component on the other side of the attachment. -/
def placements : Tree α → Tree α → Finset (Tree α)
  | .leaf a, out => {.node (.leaf a) out}
  | .node l r, out => insert (.node (.node l r) out)
      (placements l (.node r out) ∪ placements r (.node l out))

/-- All edge rootings after suppressing the input's degree-two root.
    The attachment rooting is deliberately allowed. -/
def rootings : Tree α → Finset (Tree α)
  | .leaf a => {.leaf a}
  | .node l r => placements l r ∪ placements r l

lemma rootings_nonempty (g : Tree α) : (rootings g).Nonempty := by
  cases g with
  | leaf a => simp [rootings]
  | node l r =>
      refine ⟨.node l r, Finset.mem_union_left _ ?_⟩
      cases l <;> simp [rootings, placements]

/-- UMDC minimizes the actual rooted extra-lineage cost over all gene edges. -/
def umdc (g s : Tree α) : ℕ :=
  (rootings g).inf' (rootings_nonempty g) (fun r => dc r s)

/-- Substitution of a rooted tree at each macro leaf. -/
def graft {β : Type*} (blocks : β → Tree α) : Tree β → Tree α
  | .leaf i => blocks i
  | .node l r => .node (graft blocks l) (graft blocks r)

/-- Sum of a value over macro leaves, with their multiplicities. -/
def sumLeaves {β : Type*} (f : β → ℕ) : Tree β → ℕ
  | .leaf i => f i
  | .node l r => sumLeaves f l + sumLeaves f r

end Tree

def Compatible {α : Type*} [DecidableEq α] (A C : Finset α) : Prop :=
  A ⊆ C ∨ C ⊆ A ∨ Disjoint A C

/-- Labels may be forgotten for the all-shape extraction theorem. -/
abbrev Shape := Tree Unit

/-- A pendant-clade quotient, allowing the immaterial interchange of children. -/
inductive Prunes : Shape → Shape → Prop where
  | collapse (s : Shape) : Prunes s (.leaf ())
  | node {l r a b : Shape} : Prunes l a → Prunes r b →
      Prunes (.node l r) (.node a b)
  | swap {s l r : Shape} : Prunes s (.node l r) → Prunes s (.node r l)

def caterpillar : ℕ → Shape
  | 0 => .leaf ()
  | n+1 => .node (caterpillar n) (.leaf ())

def balancedFive : Shape :=
  .node (.node (.node (.leaf ()) (.leaf ())) (.leaf ()))
    (.node (.leaf ()) (.leaf ()))

def coreC {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node (.node a b) c) d) e

def coreP {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node a b) (.node d e)) c

def coreB {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node a b) c) (.node d e)


/-- Canonical representatives of all fifteen unrooted five-taxon trees. -/
def fiveGene : Fin 15 → Tree (Fin 5) :=
  ![(.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 4)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 1)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 0)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 0)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 0)) (.leaf 2)) (.leaf 3))]

def fiveC : Tree (Fin 5) := coreC (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)
def fiveP : Tree (Fin 5) := coreP (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)
def fiveB : Tree (Fin 5) := coreB (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)

def costC : Fin 15 → ℕ := ![0,1,1,1,2,2,3,3,2,3,3,2,1,3,3]
def costP : Fin 15 → ℕ := ![0,1,1,1,2,2,2,2,2,2,2,2,1,2,2]
def costB : Fin 15 → ℕ := ![0,2,2,1,3,3,4,4,3,4,4,3,1,4,4]

/-- Published MSC laws, with topology order fixed by `fiveGene`.
    The Kingman process-to-law identity is a cited background input. -/
def lawC (X Y Z : ℝ) : Fin 15 → ℝ :=
  let a := 1-2*X/3-2*Y/3+X*Y/3+X*Y^3/18+X*Y^3*Z^6/90
  let b := Y/3-X*Y/6-X*Y^3/9+X*Y^3*Z^6/90
  let c := Y/3-X*Y/6-X*Y^3/18-2*X*Y^3*Z^6/45
  let d := X/3-X*Y/3+X*Y^3/18+X*Y^3*Z^6/90
  let e := X*Y/6-X*Y^3/9+X*Y^3*Z^6/90
  let f := X*Y/6-X*Y^3/18-2*X*Y^3*Z^6/45
  let h := X*Y^3/18+X*Y^3*Z^6/90
  ![a,b,c,d,e,f,h,h,f,h,h,e,d,h,h]

def lawB (X Y Z : ℝ) : Fin 15 → ℝ :=
  let r := X*Y^3*Z/15
  let q := X*Y*Z*(5-3*Y^2)/30
  let p := q+Y*Z*(1-X)/3
  let c := X/3-X*Y*Z/3+r
  let a := 1-2*X/3-2*Y*Z/3+X*Y*Z/3+r
  ![a,p,p,c,q,q,r,r,q,r,r,q,c,r,r]

def gapC (X Y Z : ℝ) : ℝ := X*Y^3*(5+Z^6)/15
def gapB (X Y Z : ℝ) : ℝ := Y*Z*(2/3+X/3+X*Y^2/5)


inductive CoreKind where
  | caterpillar
  | balanced
  deriving DecidableEq

def trueCore : CoreKind → Tree (Fin 5)
  | .caterpillar => fiveC
  | .balanced => fiveB

def coreLaw : CoreKind → ℝ → ℝ → ℝ → Fin 15 → ℝ
  | .caterpillar => lawC
  | .balanced => lawB

def coreGap : CoreKind → ℝ → ℝ → ℝ → ℝ
  | .caterpillar => gapC
  | .balanced => gapB

def differenceBudget (kind : CoreKind) (n : ℕ) : ℝ :=
  match kind with
  | .caterpillar => 2*(n-2:ℕ)
  | .balanced => (n-2:ℕ)

def Distribution {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

def expectation {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * D ω

noncomputable def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then p ω else 0

open MeasureTheory

/-- Rate of the first merger with n+3 entering Kingman lineages. -/
def CollapseRate (n : ℕ) : ℝ := ((n : ℝ)+3)*((n : ℝ)+2)/2

def CollapseCoeff (n : ℕ) : ℝ := 3*((n : ℝ)+1)/((n : ℝ)+3)

/-- Standard first-holding-time identities, without an assumed collapse bound. -/
structure CollapseRecurrence (f : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ n, Continuous (f n)
  base : ∀ t, 0 ≤ t → f 0 t = Real.exp (-t)
  step : ∀ n t, 0 ≤ t →
    f (n+1) t = Real.exp (-(CollapseRate n*t)) +
      ∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n*s)) * f n (t-s)

def enteringTail (f : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 1 then 0 else f (k-2) t

def rootSwap {α : Type*} : Tree α → Tree α
  | .leaf a => .leaf a
  | .node l r => .node r l

def coreScoreGap (kind : CoreKind) (j : Fin 15) : ℝ :=
  (Tree.umdc (fiveGene j) (trueCore kind):ℝ) - Tree.umdc (fiveGene j) fiveP

def scoreGap {α : Type*} [DecidableEq α] (kind : CoreKind)
    (S : Fin 5 → Tree α) (g : Tree α) : ℝ :=
  (Tree.umdc g (Tree.graft S (trueCore kind)):ℝ) - Tree.umdc g (Tree.graft S fiveP)


/-- All ordered rooted trees of bounded height with exactly the specified taxa. -/
def enumerateTrees : ℕ → Finset (Fin 5) → Finset (Tree (Fin 5))
  | 0, _ => ∅
  | n+1, U =>
      (if U.card = 1 then U.image Tree.leaf else ∅) ∪
      U.powerset.biUnion (fun A =>
        if A.Nonempty ∧ (U \ A).Nonempty then
          ((enumerateTrees n A).product (enumerateTrees n (U \ A))).image
            (fun p => Tree.node p.1 p.2)
        else ∅)

namespace Tree

def firstLabel : Tree (Fin 5) → ℕ
  | .leaf a => a.val
  | .node l r => min (firstLabel l) (firstLabel r)

/-- Forget only child order, choosing the child with the smallest label first. -/
def canonical : Tree (Fin 5) → Tree (Fin 5)
  | .leaf a => .leaf a
  | .node l r => if firstLabel l ≤ firstLabel r
      then .node (canonical l) (canonical r)
      else .node (canonical r) (canonical l)

end Tree

/-- Explicit canonical representatives of all 105 rooted five-taxon topologies. -/
def fiveSpecies : Fin 105 → Tree (Fin 5) :=
  ![(.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 4)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 4)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4)) (.leaf 3)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 4)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 4)) (.leaf 1)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 4)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 4)) (.leaf 3)) (.leaf 1)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 4)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 4)) (.leaf 1)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2)) (.leaf 1)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 1)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 1)) (.leaf 3)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3)) (.leaf 1)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.leaf 4)) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))) (.leaf 4)) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 4))) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 4))) (.leaf 3)) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))) (.leaf 4)) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 4))) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 4))) (.leaf 3)) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 3) (.leaf 4))) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.node (.leaf 3) (.leaf 4))) (.leaf 2)) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 4))) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.leaf 4))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.node (.leaf 2) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4)) (.node (.leaf 2) (.leaf 3))),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 4))) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.leaf 4))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.node (.leaf 3) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3)) (.node (.leaf 1) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 4)) (.node (.leaf 1) (.leaf 3))),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 4))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 2) (.leaf 4))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 1)) (.node (.leaf 2) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.node (.leaf 1) (.leaf 4))),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 4)) (.node (.leaf 1) (.leaf 2))),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 1) (.leaf 2))) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 1) (.leaf 3))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 2) (.leaf 3))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 3)) (.node (.leaf 1) (.leaf 2))),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3))) (.leaf 4)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 4))) (.leaf 3)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.leaf 2))) (.leaf 4)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.leaf 4))) (.leaf 2)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 4)) (.leaf 2))) (.leaf 3)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 4)) (.leaf 3))) (.leaf 2)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 2) (.leaf 3)) (.leaf 4))) (.leaf 1)),
    (.node (.node (.leaf 0) (.node (.node (.leaf 2) (.leaf 4)) (.leaf 3))) (.leaf 1)),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))) (.leaf 4)),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 4)))) (.leaf 3)),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.node (.leaf 3) (.leaf 4)))) (.leaf 2)),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))) (.node (.leaf 3) (.leaf 4))),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))) (.node (.leaf 2) (.leaf 4))),
    (.node (.node (.leaf 0) (.node (.leaf 1) (.leaf 4))) (.node (.leaf 2) (.leaf 3))),
    (.node (.node (.leaf 0) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4)))) (.leaf 1)),
    (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))) (.node (.leaf 1) (.leaf 4))),
    (.node (.node (.leaf 0) (.node (.leaf 2) (.leaf 4))) (.node (.leaf 1) (.leaf 3))),
    (.node (.node (.leaf 0) (.node (.leaf 3) (.leaf 4))) (.node (.leaf 1) (.leaf 2))),
    (.node (.node (.leaf 0) (.leaf 1)) (.node (.node (.leaf 2) (.leaf 3)) (.leaf 4))),
    (.node (.node (.leaf 0) (.leaf 1)) (.node (.node (.leaf 2) (.leaf 4)) (.leaf 3))),
    (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4)))),
    (.node (.node (.leaf 0) (.leaf 2)) (.node (.node (.leaf 1) (.leaf 3)) (.leaf 4))),
    (.node (.node (.leaf 0) (.leaf 2)) (.node (.node (.leaf 1) (.leaf 4)) (.leaf 3))),
    (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.node (.leaf 3) (.leaf 4)))),
    (.node (.node (.leaf 0) (.leaf 3)) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 4))),
    (.node (.node (.leaf 0) (.leaf 3)) (.node (.node (.leaf 1) (.leaf 4)) (.leaf 2))),
    (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 4)))),
    (.node (.node (.leaf 0) (.leaf 4)) (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3))),
    (.node (.node (.leaf 0) (.leaf 4)) (.node (.node (.leaf 1) (.leaf 3)) (.leaf 2))),
    (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 4))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 4)) (.leaf 3))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 2)) (.leaf 4))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 4)) (.leaf 2))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 2)) (.leaf 3))),
    (.node (.leaf 0) (.node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 3)) (.leaf 2))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))) (.leaf 4))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.node (.leaf 2) (.leaf 4))) (.leaf 3))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.node (.leaf 3) (.leaf 4))) (.leaf 2))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4)))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.leaf 4)))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 4)) (.node (.leaf 2) (.leaf 3)))),
    (.node (.leaf 0) (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.leaf 4)))),
    (.node (.leaf 0) (.node (.leaf 1) (.node (.node (.leaf 2) (.leaf 4)) (.leaf 3)))),
    (.node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4)))))]

/-- The two nontrivial splits of each unrooted quintet, represented by its cherries. -/
def fiveCherries : Fin 15 → Finset (Finset (Fin 5)) :=
  ![{{0, 1}, {3, 4}},
    {{0, 1}, {2, 4}},
    {{0, 1}, {2, 3}},
    {{0, 2}, {3, 4}},
    {{0, 2}, {1, 4}},
    {{0, 2}, {1, 3}},
    {{0, 3}, {2, 4}},
    {{0, 3}, {1, 4}},
    {{0, 3}, {1, 2}},
    {{0, 4}, {2, 3}},
    {{0, 4}, {1, 3}},
    {{0, 4}, {1, 2}},
    {{1, 2}, {3, 4}},
    {{1, 3}, {2, 4}},
    {{1, 4}, {2, 3}}]

/-- Root each unrooted quintet at its central pendant edge. -/
def fivePseudo : Fin 15 → Tree (Fin 5) :=
  ![(.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.leaf 4))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 4))) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.leaf 4))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 4))) (.leaf 3)),
    (.node (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 2) (.leaf 4))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 4))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))) (.leaf 4)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 2) (.leaf 3))) (.leaf 1)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 1) (.leaf 3))) (.leaf 2)),
    (.node (.node (.node (.leaf 0) (.leaf 4)) (.node (.leaf 1) (.leaf 2))) (.leaf 3)),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4)))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.leaf 4)))),
    (.node (.leaf 0) (.node (.node (.leaf 1) (.leaf 4)) (.node (.leaf 2) (.leaf 3))))]

def fiveUnderlying : Fin 105 → Fin 15 := ![0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,14,14,13,13,12,12,2,1,0,0,1,2,5,4,3,3,4,5,8,7,6,6,7,8,11,10,9,9,10,11,11,8,10,5,7,4,2,1,9,6,3,12,13,14,0,14,13,12,2,1,0,5,4,3,8,7,6,11,10,9,11,8,10,5,7,4,9,6,3,12,13,14,2,1,0]

def fiveShared (i j : Fin 15) : ℕ := (fiveCherries i ∩ fiveCherries j).card

def fivePenalty (k : Fin 105) (j : Fin 15) : ℕ :=
  Tree.umdc (fiveGene j) (fiveSpecies k) -
    Tree.umdc (fiveGene j) (fivePseudo (fiveUnderlying k))

def fiveExpected (w : Fin 15 → ℝ) (s : Tree (Fin 5)) : ℝ :=
  ∑ j, w j * (Tree.umdc (fiveGene j) s : ℝ)

def fivePairWeight (w : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  ∑ j, w j * (fiveShared i j : ℝ)

def fivePenaltyWeight (w : Fin 15 → ℝ) (k : Fin 105) : ℝ :=
  ∑ j, w j * (fivePenalty k j : ℝ)

def FiveMinimizer (w : Fin 15 → ℝ) (s : Tree (Fin 5)) : Prop :=
  s.Valid ∧ s.taxa = Finset.univ ∧
    ∀ t : Tree (Fin 5), t.Valid → t.taxa = Finset.univ →
      fiveExpected w s ≤ fiveExpected w t

/-- The known split-greedy boundary, here used for the UMDC classification. -/
def fiveBoundary (X Y Z : ℝ) : ℝ :=
  18*(1-Y)-3*X*Y+X*Y^3*(2+Z^6)

/-- The published pseudocaterpillar MSC law, ordered as `fiveGene`. -/
def lawP (X Y Z : ℝ) : Fin 15 → ℝ :=
  let a := 1-2*X/3-2*Y/3+4*X*Y/9-2*X*Y*Z^6/45
  let b := Y*(X*Z^6-25*X+30)/90
  let c := X*(Y*Z^6-25*Y+30)/90
  let d := X*Y*(Z^6+5)/90
  let e := X*Y*(5-2*Z^6)/45
  ![a,b,b,c,d,d,d,e,d,d,e,d,c,d,d]


/-- Integer shared-cherry certificate, checked against the literal sets. -/
def fiveSharedValues : Fin 15 → Fin 15 → ℕ :=
  ![![2,1,1,1,0,0,0,0,0,0,0,0,1,0,0],
    ![1,2,1,0,0,0,1,0,0,0,0,0,0,1,0],
    ![1,1,2,0,0,0,0,0,0,1,0,0,0,0,1],
    ![1,0,0,2,1,1,0,0,0,0,0,0,1,0,0],
    ![0,0,0,1,2,1,0,1,0,0,0,0,0,0,1],
    ![0,0,0,1,1,2,0,0,0,0,1,0,0,1,0],
    ![0,1,0,0,0,0,2,1,1,0,0,0,0,1,0],
    ![0,0,0,0,1,0,1,2,1,0,0,0,0,0,1],
    ![0,0,0,0,0,0,1,1,2,0,0,1,1,0,0],
    ![0,0,1,0,0,0,0,0,0,2,1,1,0,0,1],
    ![0,0,0,0,0,1,0,0,0,1,2,1,0,1,0],
    ![0,0,0,0,0,0,0,0,1,1,1,2,1,0,0],
    ![1,0,0,1,0,0,0,0,1,0,0,1,2,0,0],
    ![0,1,0,0,0,1,1,0,0,0,1,0,0,2,0],
    ![0,0,1,0,1,0,0,1,0,1,0,0,0,0,2]]


/-- Literal unrooted cherry splits extracted from a rooted representative. -/
def Tree.unrootedCherries (s : Tree (Fin 5)) : Finset (Finset (Fin 5)) :=
  (s.clades.filter (fun A => A.card = 2)) ∪
    (s.clades.filter (fun A => (Finset.univ \ A).card = 2)).image
      (fun A => Finset.univ \ A)

def fiveSplitWeight (w : Fin 15 → ℝ) (A : Finset (Fin 5)) : ℝ :=
  ∑ j, if A ∈ fiveCherries j then w j else 0

end UMDCBias

end
-- END SHARED DEFINITIONS

open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
open UMDCBias UMDCBias.Tree

namespace UMDCBiasChallenge

local notation "Tree" => UMDCBias.Tree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Tree.root_rotation_nondecreasing (C : Finset α) (a b out : Tree α)
    (hout : ¬out.taxa ⊆ C) :
    lineages C (.node (.node a b) out) ≤
      lineages C (.node a (.node b out)) := by
  sorry

theorem Tree.common_clade_root_clamp {s t out r : Tree α}
    (hs : s.Valid) (hclade : t.taxa ∈ s.clades)
    (hdisjoint : Disjoint t.taxa out.taxa) (hr : r ∈ placements t out) :
    dc (.node t out) s ≤ dc r s := by
  sorry

theorem Tree.rooted_graft_cost {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (g s : Tree β) (vg : g.Valid) (cover : s.taxa ⊆ g.taxa) :
    dc (graft G g) (graft S s) = dc g s + sumLeaves (fun i => dc (G i) (S i)) s := by
  sorry

theorem Tree.umdc_graft [Fintype β] {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (l r s : Tree β) (vg : (node l r).Valid)
    (fullg : (node l r).taxa = Finset.univ) (fulls : s.taxa = Finset.univ)
    (vgraft : (graft G (.node l r)).Valid) (vs : (graft S s).Valid) :
    umdc (graft G (.node l r)) (graft S s) =
      umdc (.node l r) s + sumLeaves (fun i => dc (G i) (S i)) s := by
  sorry

theorem all_shapes_at_least_six_have_bad_core (s : Shape) (hn : 6 ≤ s.tips) :
    Prunes s (caterpillar 4) ∨ Prunes s balancedFive := by
  sorry

theorem six_tip_core_threshold_sharp :
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      (caterpillar 4) ∧
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      balancedFive := by
  sorry

theorem five_cost_table (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveC = costC j ∧
    Tree.umdc (fiveGene j) fiveP = costP j ∧
    Tree.umdc (fiveGene j) fiveB = costB j := by
  sorry

theorem five_pointwise_dominance (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveC ∧
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveB := by
  sorry

theorem five_expected_gaps (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j * ((Tree.umdc (fiveGene j) fiveC:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapC X Y Z ∧
    (∑ j, lawB X Y Z j * ((Tree.umdc (fiveGene j) fiveB:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapB X Y Z := by
  sorry

theorem five_gaps_positive {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    0 < gapC X Y Z ∧ 0 < gapB X Y Z := by
  sorry

theorem five_candidate_rooting : rootSwap fiveP ∈ Tree.rootings fiveC ∧
    rootSwap fiveP ∈ Tree.rootings fiveB := by
  sorry

theorem five_laws_normalize (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j) = 1 ∧ (∑ j, lawB X Y Z j) = 1 := by
  sorry

theorem Tree.grafted_candidate_rooting (S : Fin 5 → Tree α) (kind : CoreKind) :
    graft S (rootSwap fiveP) ∈ rootings (graft S (trueCore kind)) := by
  sorry

theorem Tree.grafted_candidate_same_score (S : Fin 5 → Tree α) (g : Tree α) :
    umdc g (graft S (rootSwap fiveP)) = umdc g (graft S fiveP) := by
  sorry

theorem Tree.five_grafted_gaps {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid) (j : Fin 15) :
    ((umdc (graft G (fiveGene j)) (graft S fiveC):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costC j:ℤ) - costP j ∧
    ((umdc (graft G (fiveGene j)) (graft S fiveB):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costB j:ℤ) - costP j := by
  sorry

theorem half_parameter_gaps : gapC (1/2) (1/2) (1/2) = 107/5120 ∧
    gapB (1/2) (1/2) (1/2) = 103/480 := by
  sorry

theorem Tree.full_umdc_budget {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (kind : CoreKind) (g : Tree α) (vg : g.Valid)
    (hn : 2 ≤ (graft S fiveC).taxa.card) :
    |(umdc g (graft S (trueCore kind)):ℤ) - umdc g (graft S fiveP)| ≤
      CoreKind.casesOn kind (2*((graft S fiveC).taxa.card-2:ℕ) : ℤ)
        ((graft S fiveC).taxa.card-2:ℕ) := by
  sorry

theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  sorry

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  sorry

theorem isolation_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : Distribution p) (failure : ι → Ω → Prop) (T : ℝ)
    (tails : ∀ i, mass p (failure i) ≤ 3*Real.exp (-T)) :
    mass p (fun ω => ∃ i, failure i ω) ≤ 3*(Fintype.card ι:ℝ)*Real.exp (-T) := by
  sorry

theorem finite_mixture_gap {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) (index : Ω → ι)
    (law f : ι → ℝ) (D : Ω → ℝ) {δ B ε : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (gap : (∑ j, law j * f j) = δ)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) = mass p E * law j)
    (good : ∀ ω, E ω → D ω = f (index ω))
    (bad : ∀ ω, ¬E ω → -B ≤ D ω)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    δ - (δ+B)*ε ≤ expectation p D := by
  sorry

theorem grafted_expected_advantage {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (kind : CoreKind) (p : Ω → ℝ) (hp : Distribution p)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (vS : ∀ i, (S i).Valid) (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : Ω → Tree α) (vGene : ∀ ω, (gene ω).Valid)
    (E : Ω → Prop) (index : Ω → Fin 15) (inside : Ω → Fin 5 → Tree α)
    (good : ∀ ω, E ω → gene ω = Tree.graft (inside ω) (fiveGene (index ω)))
    (same : ∀ ω, E ω → ∀ i, (inside ω i).taxa = (S i).taxa)
    (valid : ∀ ω, E ω → ∀ i, (inside ω i).Valid)
    {X Y Z ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) =
      mass p E * coreLaw kind X Y Z j)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    coreGap kind X Y Z -
      (coreGap kind X Y Z + differenceBudget kind (Tree.graft S fiveC).taxa.card)*ε ≤
      expectation p (fun ω => scoreGap kind S (gene ω)) := by
  sorry

theorem isolation_threshold {δ B r T ε : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : 0 < r) (hT : Real.log (6*r*(δ+B)/δ) ≤ T)
    (hε : ε ≤ 3*r*Real.exp (-T)) : δ/2 ≤ δ-(δ+B)*ε := by
  sorry

theorem sample_umdc_truth_probability_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : CoreKind)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : ℕ → Ω → Tree α) (valid : ∀ i ω, (gene i ω).Valid)
    {γ : ℝ} (hγ : 0 < γ)
    (square : ∀ i, MemLp (fun ω => scoreGap kind S (gene i ω)) 2 μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (means : ∀ i, γ ≤ ∫ ω, scoreGap kind S (gene i ω) ∂μ)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ)) ≤
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)} ≤
      ENNReal.ofReal ((differenceBudget kind (Tree.graft S fiveC).taxa.card)^2 / ((m:ℝ)*γ^2)) := by
  sorry

theorem iid_umdc_eventually_wrong {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) (kind : CoreKind) (S : Fin 5 → Tree α)
    (gene : ℕ → Ω → Tree α)
    (integrable : Integrable (fun ω => scoreGap kind S (gene 0 ω)) μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (identical : ∀ i, IdentDistrib (fun ω => scoreGap kind S (gene i ω))
      (fun ω => scoreGap kind S (gene 0 ω)) μ μ)
    (positive : 0 < ∫ ω, scoreGap kind S (gene 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)) <
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ) := by
  sorry

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ r, score chosen ≤ score r) : chosen ≠ truth := by
  sorry

theorem five_species_complete (s : Tree (Fin 5)) (hs : s.Valid)
    (full : s.taxa = Finset.univ) :
    ∃ k : Fin 105, s.canonical = fiveSpecies k := by
  sorry

theorem five_species_table_distinct : Function.Injective fiveSpecies := by
  sorry

theorem five_pseudo_cost (i j : Fin 15) :
    Tree.umdc (fiveGene j) (fivePseudo i) + fiveShared i j = 2 := by
  sorry

theorem five_cherries_complete (A B : Finset (Fin 5))
    (hA : A.card = 2) (hB : B.card = 2) (hd : Disjoint A B) :
    ∃ i : Fin 15, fiveCherries i = {A,B} := by
  sorry

theorem five_cherries_sound (j : Fin 15) :
    fiveCherries j = (fiveGene j).unrootedCherries := by
  sorry

theorem five_dominating_root_same_unrooted (k : Fin 105) :
    ∃ r ∈ Tree.rootings (fiveSpecies k),
      r.canonical = fivePseudo (fiveUnderlying k) := by
  sorry

theorem five_pair_weight_is_split_sum (w : Fin 15 → ℝ) (i : Fin 15) :
    fivePairWeight w i = ∑ A ∈ fiveCherries i, fiveSplitWeight w A := by
  sorry

theorem five_candidate_dominance (k : Fin 105) (j : Fin 15) :
    Tree.umdc (fiveGene j) (fivePseudo (fiveUnderlying k)) ≤
      Tree.umdc (fiveGene j) (fiveSpecies k) := by
  sorry

theorem five_nonpseudo_strict_cell (k : Fin 105)
    (hne : fiveSpecies k ≠ fivePseudo (fiveUnderlying k)) :
    ∃ j : Fin 15, 0 < fivePenalty k j := by
  sorry

theorem five_score_decomposition (w : Fin 15 → ℝ) (k : Fin 105) :
    fiveExpected w (fiveSpecies k) = 2*(∑ j, w j) -
      fivePairWeight w (fiveUnderlying k) + fivePenaltyWeight w k := by
  sorry

theorem five_matching_attains_minimum (w : Fin 15 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : Fin 15) (hmax : ∀ j, fivePairWeight w j ≤ fivePairWeight w i) :
    FiveMinimizer w (fivePseudo i) ∧
      fiveExpected w (fivePseudo i) = 2*(∑ j, w j) - fivePairWeight w i := by
  sorry

theorem five_minimizer_iff_matching (w : Fin 15 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (k : Fin 105) :
    FiveMinimizer w (fiveSpecies k) ↔
      (∀ i : Fin 15, fivePairWeight w i ≤ fivePairWeight w (fiveUnderlying k)) ∧
        fivePenaltyWeight w k = 0 := by
  sorry

theorem five_full_support_minimizers (w : Fin 15 → ℝ) (hw : ∀ j, 0 < w j)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer w s ↔ ∃ i : Fin 15, s.canonical = fivePseudo i ∧
      ∀ j : Fin 15, fivePairWeight w j ≤ fivePairWeight w i := by
  sorry

theorem five_boundary_identity (X Y Z : ℝ) :
    fiveExpected (lawC X Y Z) (fivePseudo 2) -
      fiveExpected (lawC X Y Z) (fivePseudo 0) = fiveBoundary X Y Z / 18 := by
  sorry

theorem lawP_normalize (X Y Z : ℝ) : (∑ j, lawP X Y Z j) = 1 := by
  sorry

theorem five_pseudocaterpillar_minimizer {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawP X Y Z) s ↔ s.canonical = fivePseudo 0 := by
  sorry

theorem five_balanced_minimizer {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawB X Y Z) s ↔ s.canonical = fivePseudo 0 := by
  sorry

theorem five_caterpillar_minimizers {X Y Z : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (hZ : 0 < Z) (hZ1 : Z < 1)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer (lawC X Y Z) s ↔
      (s.canonical = fivePseudo 0 ∧ 0 ≤ fiveBoundary X Y Z) ∨
      (s.canonical = fivePseudo 2 ∧ fiveBoundary X Y Z ≤ 0) := by
  sorry

end UMDCBiasChallenge
