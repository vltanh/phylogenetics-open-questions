import Mathlib

/-! Canonical definitions for the source-reviewed, uncompiled UMDC draft. -/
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
def fiveGene (j : Fin 15) : Tree (Fin 5) :=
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
    (.node (.node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 0)) (.leaf 2)) (.leaf 3))][j]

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

end UMDCBias
