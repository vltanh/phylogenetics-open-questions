import Mathlib

noncomputable section

open scoped BigOperators

namespace CactusChainThreshold

variable {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]

structure Input (Row Col : Type) [DecidableEq Col] where
  order : List Col
  available : Row → Finset Col
  threshold : ℕ

structure ShortCollinear (m : Input Row Col) : Prop where
  rows : 2 ≤ Fintype.card Row
  order_nodup : m.order.Nodup
  order_complete : ∀ c, c ∈ m.order
  positive : 0 < m.threshold
  short : ∀ r, (m.available r).card < 2 * m.threshold

abbrev Block (Row Col : Type) := Col × Finset Row
abbrev Refinement (Row Col : Type) := Col → Finset (Finset Row)

def refines (m : Input Row Col) (f : Refinement Row Col) : Prop :=
  ∀ c, (∀ u ∈ f c, 2 ≤ u.card ∧ ∀ r ∈ u, c ∈ m.available r) ∧
    ∀ u ∈ f c, ∀ v ∈ f c, u ≠ v → Disjoint u v

inductive Edge (Row Col : Type)
  | block (id : Block Row Col)
  | leftStub
  | rightStub
  deriving DecidableEq, Fintype

inductive Endpoint (Row Col : Type)
  | block (id : Block Row Col) (right : Bool)
  | start
  | finish
  | origin
  deriving DecidableEq

def endpoints : Edge Row Col → Endpoint Row Col × Endpoint Row Col
  | .block id => (.block id false, .block id true)
  | .leftStub => (.origin, .start)
  | .rightStub => (.finish, .origin)

noncomputable def usedEdges (f : Refinement Row Col) : Finset (Edge Row Col) := by
  classical
  exact Finset.univ.filter fun e =>
    match e with
    | .block (c, u) => u ∈ f c
    | .leftStub | .rightStub => True

def support : Edge Row Col → Finset Row
  | .block (_, rows) => rows
  | .leftStub | .rightStub => Finset.univ

def rowBlocks (m : Input Row Col) (f : Refinement Row Col) (r : Row) :
    List (Block Row Col) :=
  m.order.flatMap fun c => ((f c).filter fun u => r ∈ u).toList.map fun u => (c, u)

def adjacencies : Endpoint Row Col → List (Block Row Col) →
    List (Endpoint Row Col × Endpoint Row Col)
  | start, [] => [(start, .finish)]
  | start, block :: rest => (start, .block block false) :: adjacencies (.block block true) rest

def link {V : Type} (edges : Set (V × V)) (a b : V) : Prop :=
  (a, b) ∈ edges ∨ (b, a) ∈ edges

def firstQuotient (m : Input Row Col) (f : Refinement Row Col) (a b : Endpoint Row Col) : Prop :=
  Relation.ReflTransGen (link {p | ∃ r, p ∈ adjacencies .start (rowBlocks m f r)}) a b

def graphReach (equal : Endpoint Row Col → Endpoint Row Col → Prop)
    (edges : Set (Edge Row Col)) (a b : Endpoint Row Col) : Prop :=
  Relation.ReflTransGen
    (fun x y => equal x y ∨ link {p | ∃ e ∈ edges, endpoints e = p} x y) a b

noncomputable def threeComponents (m : Input Row Col) (f : Refinement Row Col)
    (a b : Endpoint Row Col) : Prop :=
  ∀ banned : Finset (Edge Row Col), banned.card ≤ 2 →
    graphReach (firstQuotient m f) (↑(usedEdges f \ banned) : Set (Edge Row Col)) a b

noncomputable def bridges (m : Input Row Col) (f : Refinement Row Col) :
    Finset (Edge Row Col) := by
  classical
  exact (usedEdges f).filter fun e =>
    ¬ graphReach (threeComponents m f) (↑((usedEdges f).erase e) : Set (Edge Row Col))
      (endpoints e).1 (endpoints e).2

noncomputable def bridgeDegree (m : Input Row Col) (f : Refinement Row Col)
    (x : Endpoint Row Col) : ℕ := by
  classical
  exact ((bridges m f).filter fun e =>
    threeComponents m f x (endpoints e).1 ∨ threeComponents m f x (endpoints e).2).card

noncomputable def lastQuotient (m : Input Row Col) (f : Refinement Row Col)
    (a b : Endpoint Row Col) : Prop :=
  Relation.ReflTransGen
    (fun x y => threeComponents m f x y ∨
      (bridgeDegree m f x ≠ 2 ∧ bridgeDegree m f y ≠ 2 ∧
        graphReach (threeComponents m f) (↑(bridges m f) : Set (Edge Row Col)) x y)) a b

/-- On the rebuilt cactus, the path around e loses connectivity upon deletion
    of a second edge exactly when that edge belongs to the same cycle. -/
noncomputable def cycle (m : Input Row Col) (f : Refinement Row Col)
    (e : Edge Row Col) : Finset (Edge Row Col) := by
  classical
  exact (usedEdges f).filter fun g => g = e ∨
    ¬ graphReach (lastQuotient m f) (↑(usedEdges f \ {e, g}) : Set (Edge Row Col))
      (endpoints e).1 (endpoints e).2

def isBlock : Edge Row Col → Bool
  | .block _ => true
  | _ => false

noncomputable def length (m : Input Row Col) (f : Refinement Row Col) (e : Edge Row Col) :
    ℕ := ((cycle m f e).filter fun g => isBlock g = true).card

noncomputable def weight (f : Refinement Row Col) : ℕ :=
  ∑ e ∈ (usedEdges f).filter (fun e => isBlock e = true), (support e).card

noncomputable def feasible (m : Input Row Col) (strict : Bool) (f : Refinement Row Col) :
    Prop := refines m f ∧
      ∀ e ∈ usedEdges f, strict = true ∨ length m f e ≠ 0 → m.threshold ≤ length m f e

noncomputable def optimum (m : Input Row Col) (strict : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (feasible m strict)).sup weight

noncomputable def common (m : Input Row Col) (u : Finset Row) : Finset Col := by
  classical
  exact Finset.univ.filter fun c => ∀ r ∈ u, c ∈ m.available r

def admissible (m : Input Row Col) (u : Finset Row) : Prop :=
  2 ≤ u.card ∧ m.threshold ≤ (common m u).card

def rowPacking (m : Input Row Col) (groups : Finset (Finset Row)) : Prop :=
  (∀ u ∈ groups, admissible m u) ∧
  ∀ u ∈ groups, ∀ v ∈ groups, u ≠ v → Disjoint u v

noncomputable def packingWeight (m : Input Row Col) (groups : Finset (Finset Row)) : ℕ :=
  ∑ u ∈ groups, u.card * (common m u).card

noncomputable def packingOpt (m : Input Row Col) (pairsTriples : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun groups => rowPacking m groups ∧
    (pairsTriples = true → ∀ u ∈ groups, u.card = 2 ∨ u.card = 3)).sup (packingWeight m)

noncomputable def buildRefinement (m : Input Row Col) (groups : Finset (Finset Row)) :
    Refinement Row Col := by
  classical
  exact fun c => groups.filter fun u => c ∈ common m u

noncomputable def realCost (m : Input Row Col) (cap : ℕ) (u : Finset Row) : ℕ :=
  u.card * (cap - (common m u).card)

noncomputable def fullRefinement (m : Input Row Col) : Refinement Row Col := by
  classical
  exact fun c =>
    let u := Finset.univ.filter fun r => c ∈ m.available r
    if 2 ≤ u.card then {u} else ∅

def shortCycleExample (alpha : ℕ) : Input (Fin 3) (Fin (alpha + 2)) where
  order := List.finRange (alpha + 2)
  available := fun row => Finset.univ.filter fun c =>
    c.val ≠ alpha - 1 + row.val
  threshold := alpha

end CactusChainThreshold
