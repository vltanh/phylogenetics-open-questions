import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

-- BEGIN SHARED DEFINITIONS
namespace RobustOrientations

/-- An edge-indexed undirected graph. Its two endpoints are ordered only to encode orientations.
The results apply to arbitrary finite endpoint systems and hence to finite simple graphs. -/
structure Graph (V E : Type) where
  left : E → V
  right : E → V

def Graph.Simple {V E : Type} (G : Graph V E) : Prop :=
  (∀ e, G.left e ≠ G.right e) ∧
  ∀ e f, ((G.left e = G.left f ∧ G.right e = G.right f) ∨
    (G.left e = G.right f ∧ G.right e = G.left f)) → e = f

def Graph.tail {V E : Type} (G : Graph V E) (d : E → Bool) (e : E) : V :=
  if d e then G.right e else G.left e

def Graph.head {V E : Type} (G : Graph V E) (d : E → Bool) (e : E) : V :=
  if d e then G.left e else G.right e

/-- A rational topological numbering, the standard certificate for acyclicity. -/
def Ranked {V E : Type} (G : Graph V E) (d : E → Bool) : Prop :=
  ∃ r : V → ℚ, ∀ e, r (G.tail d e) < r (G.head d e)

def Arc {V E : Type} (G : Graph V E) (d : E → Bool) (u v : V) : Prop :=
  ∃ e, G.tail d e = u ∧ G.head d e = v

/-- There is no positive-length directed closed walk. -/
def Acyclic {V E : Type} (G : Graph V E) (d : E → Bool) : Prop :=
  ∀ v, ¬ Relation.TransGen (Arc G d) v v

/-- Precisely the source and sink incidence conditions, with designated distinct vertices. -/
def Bipolar {V E : Type} (G : Graph V E) (d : E → Bool) (s t : V) : Prop :=
  s ≠ t ∧
  (∀ e, G.head d e ≠ s) ∧
  (∀ e, G.tail d e ≠ t) ∧
  (∀ v, v ≠ s → ∃ e, G.head d e = v) ∧
  (∀ v, v ≠ t → ∃ e, G.tail d e = v)

def ST {V E : Type} (G : Graph V E) (d : E → Bool) (s t : V) : Prop :=
  Bipolar G d s t ∧ Ranked G d

def flip {E : Type} [DecidableEq E] (d : E → Bool) (F : Finset E) (e : E) : Bool :=
  if e ∈ F then !(d e) else d e

def Robust {V E : Type} [DecidableEq E] (G : Graph V E) (d : E → Bool)
    (k : ℕ) : Prop :=
  ∀ F : Finset E, F.card ≤ k → Ranked G (flip d F)

def ExactlyRobust {V E : Type} [DecidableEq E] (G : Graph V E) (d : E → Bool)
    (k : ℕ) : Prop :=
  ∀ F : Finset E, F.card = k → Ranked G (flip d F)

/-- Every edge becomes a path of length `n + 1`; `n` is the number of internal vertices. -/
abbrev SubVertex (V E : Type) (n : ℕ) := V ⊕ (E × Fin n)

abbrev SubEdge (E : Type) (n : ℕ) := E × Fin (n + 1)

/-- The vertex at position `i` on the replacement path for `e`. Only `0 ≤ i ≤ n+1`
is used; the definition is total to simplify finite-path arguments. -/
def vertex {V E : Type} (G : Graph V E) (n : ℕ) (e : E) (i : ℕ) : SubVertex V E n :=
  if h0 : i = 0 then Sum.inl (G.left e)
  else if hn : i ≤ n then Sum.inr (e, ⟨i - 1, by omega⟩)
  else Sum.inl (G.right e)

def subdivide {V E : Type} (G : Graph V E) (n : ℕ) :
    Graph (SubVertex V E n) (SubEdge E n) where
  left p := vertex G n p.1 p.2.val
  right p := vertex G n p.1 (p.2.val + 1)

def lift {E : Type} (d : E → Bool) (n : ℕ) : SubEdge E n → Bool := fun p => d p.1

/-- Full replacement paths whose every edge belongs to `F`. -/
def fullPaths {E : Type} [Fintype E] [DecidableEq E]
    (n : ℕ) (F : Finset (SubEdge E n)) : Finset E :=
  Finset.univ.filter (fun e => ∀ i : Fin (n + 1), (e, i) ∈ F)

end RobustOrientations
-- END SHARED DEFINITIONS
