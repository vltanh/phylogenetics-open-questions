module

public import QuartetOracle.CubicDefs

@[expose] public section

namespace QuartetOracle

/-- An atom subtree meeting the support of each marked edge. Junctions of
the projected graph are ordinary vertices or the stubs of omitted branches. -/
structure Projection {V : Type} [DecidableEq V] [Fintype V] (G : Marked V)
    (A : Type) where
  body : Finset A
  connected : Finset A → Prop
  trace : Fin 4 → A → Prop
  host : V → A
  belongs : ∀ v, host v ∈ body
  incident : ∀ x y i, y ∈ G.adj x → G.step x y = .inr i →
    trace i (host x) ∧ trace i (host y)
  cut : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card →
    (shoreEdges G S).card = 3 →
    ∃ U ⊂ body, connected U ∧ ∀ x, x ∉ S → host x ∈ U

def irreducible {V A : Type} [DecidableEq V] [Fintype V] {G : Marked V}
    (P : Projection G A) :=
  ∀ U ⊂ P.body, P.connected U → ¬ (∀ i, ∃ a ∈ U, P.trace i a)

/-- Neighbor data for an arbitrary framed extension containing every
incidence from a junction in the subdivided graph. -/
def extension {V : Type} (G : Marked V) (E : Graph (Sum V (Fin 4))) :=
  ∀ x y, y ∈ G.adj x → E (.inl x) (G.step x y)

def exposed {V : Type} (E : Graph (Sum V (Fin 4))) (S : Finset V)
    (T : Finset (Sum V (Fin 4))) :=
  ∀ x ∈ S, ∀ z, E (.inl x) z → z ∈ T ∨ ∃ y ∈ S, z = .inl y

/-- Rooted tree data for a nonempty connected set of occurrences per label. -/
structure Occurrences (I Z : Type) where
  level : Z → ℕ
  above : Z → Z → Prop
  top : I → Z
  atNode : I → Z → Prop
  above_of_level : ∀ x y z, above x z → above y z → level x ≤ level y → above x y
  starts : ∀ i z, atNode i z → above (top i) z
  interval : ∀ i z u, atNode i z → above (top i) u → above u z → atNode i u

def betweenPositions (a b c : ℕ) :=
  (a < c ∧ c < b) ∨ (c < b ∧ b < a) ∨ (b < a ∧ a < c)

def alternates (a b c d : ℕ) :=
  ¬ (betweenPositions a b c ↔ betweenPositions a b d)

def probeRegions {I R : Type} (change : I → R → Prop) (reads : Finset R) :=
  ∀ i, ∃ r ∈ reads, change i r


/-- Two poles at 0 and 1. Marks 2,3 occur on one edge in that order.
Marks 4,5 are on another edge in order if b is true, and otherwise
are on separate edges. -/
def thetaEdges (b : Bool) : Finset (Fin 6 × Fin 6) :=
  {(0,2), (2,3), (3,1), (0,4), (5,1)} ∪
    (if b then {(4,5), (0,1)} else {(4,1), (0,5)})

def theta (b : Bool) : Graph (Fin 6) :=
  fun i j => (i,j) ∈ thetaEdges b ∨ (j,i) ∈ thetaEdges b


/-- Cycle on the indices below n. Larger natural numbers are isolated. -/
def rim (n : ℕ) : Graph ℕ :=
  fun x y => x < n ∧ y < n ∧ (x + 1 = y ∨ y + 1 = x ∨
    (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0))

def straight (i j : ℕ) := fun x => min i j ≤ x ∧ x ≤ max i j
def around (i j : ℕ) := fun x => x ≤ min i j ∨ max i j ≤ x


inductive ProbeTree (R B O : Type) where
  | stop (answer : O)
  | ask (row : R) (next : B → ProbeTree R B O)

def ProbeTree.answer {R B O : Type} (values : R → B) : ProbeTree R B O → O
  | .stop a => a
  | .ask r next => answer values (next (values r))

def ProbeTree.rows {R B O : Type} [DecidableEq R] (values : R → B) :
    ProbeTree R B O → Finset R
  | .stop _ => ∅
  | .ask r next => insert r (rows values (next (values r)))


def simpleGraphRel {U : Type} (E : Graph U) :=
  Symmetry E ∧ ∀ x, ¬E x x

def maximalFailure {U : Type} (E : Graph U) (a b c d : U) :=
  simpleGraphRel E ∧ ¬Quartet E a b c d ∧
    ∀ F : Graph U, simpleGraphRel F → E ≤ F → ¬Quartet F a b c d → F ≤ E

end QuartetOracle
