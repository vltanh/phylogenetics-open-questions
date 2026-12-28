import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation

-- BEGIN SHARED DEFINITIONS
namespace SBiX

/-- A rooted binary subtree, with a label at each leaf. -/
inductive RTree (α : Type) where
  | leaf : α → RTree α
  | fork : RTree α → RTree α → RTree α
  deriving DecidableEq

namespace RTree

def leaves : RTree α → List α
  | leaf a => [a]
  | fork a b => a.leaves ++ b.leaves

/-- Pauplin leaf weights: each binary branch halves the incoming mass. -/
def avg (f : α → ℚ) : RTree α → ℚ
  | leaf a => f a
  | fork a b => (avg f a + avg f b) / 2

end RTree

/-- Joining the roots by an edge constructs an unrooted binary tree. -/
structure ETree (α : Type) where
  left : RTree α
  right : RTree α
  deriving DecidableEq

/-- Each of the six taxa appears exactly once. -/
def LeafLabelled (T : ETree (Fin 6)) : Prop :=
  (T.left.leaves ++ T.right.leaves).Nodup ∧
  ∀ a : Fin 6, a ∈ T.left.leaves ++ T.right.leaves

/-- The frustration in Tria et al., equation (2). -/
def frustration (d : α → α → ℚ) (k : ℕ) (a b c e : α) : ℚ :=
  let s := d a b + d c e
  let t := min (d a c + d b e) (d a e + d b c)
  max 0 ((s - t) / (s + t) ^ k)

/-- The four rooted-subtree average in their equation (3). -/
def cost (d : α → α → ℚ) (k : ℕ) (A B C D : RTree α) : ℚ :=
  A.avg fun a => B.avg fun b => C.avg fun c => D.avg fun e =>
    frustration d k a b c e

/-- These constructors are the two orientations of an actual NNI at an edge
adjacent to the distinguished root edge; they suffice for the obstruction. -/
inductive Improves (d : α → α → ℚ) (k : ℕ) : ETree α → ETree α → Prop where
  | left (A B C D : RTree α)
      (h : cost d k D B A C < cost d k D A B C) :
      Improves d k ⟨.fork A (.fork B C), D⟩ ⟨.fork B (.fork A C), D⟩
  | right (A B C D : RTree α)
      (h : cost d k D B A C < cost d k D A B C) :
      Improves d k ⟨D, .fork A (.fork B C)⟩ ⟨D, .fork B (.fork A C)⟩

/-- Even this one-way property is necessary for a sign-compatible potential. -/
def DecreasingPotential {β : Type*} [Preorder β] (d : Fin 6 → Fin 6 → ℚ) (k : ℕ)
    (F : ETree (Fin 6) → β) : Prop :=
  ∀ T U, LeafLabelled T → LeafLabelled U → Improves d k T U → F U < F T

/-- A strict metric: zero diagonal, symmetry, positive off diagonal, and strict
triangle inequality for three pairwise distinct taxa. -/
def StrictMetric (d : Fin 6 → Fin 6 → ℚ) : Prop :=
  (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧
  (∀ a b, a ≠ b → 0 < d a b) ∧
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c → d a c < d a b + d b c)

/-- An integer distance matrix; every off-diagonal entry is between 5 and 9. -/
def witness : Fin 6 → Fin 6 → ℚ :=
  ![![0,5,8,8,9,6], ![5,0,9,9,6,5], ![8,9,0,8,5,5],
    ![8,9,8,0,9,7], ![9,6,5,9,0,5], ![6,5,5,7,5,0]]

def l0 : RTree (Fin 6) := .fork (.leaf 0) (.fork (.leaf 1) (.leaf 2))
def l1 : RTree (Fin 6) := .fork (.leaf 1) (.fork (.leaf 0) (.leaf 2))
def r0 : RTree (Fin 6) := .fork (.leaf 3) (.fork (.leaf 4) (.leaf 5))
def r1 : RTree (Fin 6) := .fork (.leaf 4) (.fork (.leaf 3) (.leaf 5))

def t0 : ETree (Fin 6) := ⟨l0,r0⟩
def t1 : ETree (Fin 6) := ⟨l1,r0⟩
def t2 : ETree (Fin 6) := ⟨l1,r1⟩
def t3 : ETree (Fin 6) := ⟨l0,r1⟩

/-- Multiplying all distances by a scalar. -/
def scaled (d : α → α → ℚ) (c : ℚ) : α → α → ℚ := fun a b => c * d a b

end SBiX

namespace SBiX

/-- An exact binary alignment producing the obstruction. -/
def sequences : Fin 6 → List Bool :=
  ![[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    [false, false, true, false, false, false, true, false, false, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false, false, false],
    [false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, true, true, true],
    [true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true],
    [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true]]

/-- Number of mismatching aligned sites. All sequences below have equal length. -/
def hamming : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: x, b :: y => (if a = b then 0 else 1) + hamming x y

def sequenceDistance (i j : Fin 6) : ℚ :=
  (hamming (sequences i) (sequences j) : ℚ) / 26

/-- Append invariant sites; pairwise mismatch counts are unchanged. -/
def padded (m : ℕ) (i : Fin 6) : List Bool := sequences i ++ List.replicate m false

def paddedDistance (m : ℕ) (i j : Fin 6) : ℚ :=
  (hamming (padded m i) (padded m j) : ℚ) / ((26 + m : ℕ) : ℚ)

end SBiX
-- END SHARED DEFINITIONS

namespace SBiXChallenge
open SBiX

theorem strict_metric_without_potential {β : Type*} [Preorder β] :
    ∃ d, StrictMetric d ∧ ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential d 5 F := by
  sorry

theorem no_potential_scaled {β : Type*} [Preorder β] (c : ℚ) (hc : 0 < c) :
    StrictMetric (scaled witness c) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (scaled witness c) 5 F := by
  sorry

theorem hamming_counterexample {β : Type*} [Preorder β] :
    (∀ i, (sequences i).length = 26) ∧ StrictMetric sequenceDistance ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential sequenceDistance 5 F := by
  sorry

theorem padded_hamming_counterexample {β : Type*} [Preorder β] (m : ℕ) :
    (∀ i, (padded m i).length = 26 + m) ∧ StrictMetric (paddedDistance m) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (paddedDistance m) 5 F := by
  sorry

end SBiXChallenge
