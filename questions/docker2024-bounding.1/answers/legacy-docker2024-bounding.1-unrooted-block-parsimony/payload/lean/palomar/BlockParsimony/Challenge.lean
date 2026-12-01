import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Finite incidence graphs.  Edges are distinguishable and have two endpoints;
there is no direction in the walk semantics.  The core theorem therefore also
allows parallel edges.  Phylogenetic applications use simple loopless graphs.

The cycle condition below is a literal condition on walks, not an assumed
parsimony inequality.  A simple path avoiding its closing edge forms a cycle.
An ordinary block partition satisfies this condition.
-/
namespace BlockParsimony

open scoped BigOperators

structure Incidence (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E B C : Type*}

def Joins (N : Incidence V E) (e : E) (u v : V) : Prop :=
  (N.tail e = u ∧ N.head e = v) ∨ (N.tail e = v ∧ N.head e = u)

inductive Walk (N : Incidence V E) : V → V → Type _
  | nil (u : V) : Walk N u u
  | cons {u v w : V} (e : E) (h : Joins N e u v) (p : Walk N v w) : Walk N u w

namespace Walk
variable {N : Incidence V E} {u v : V}

def vertices : {u v : V} → Walk N u v → List V
  | _, _, .nil u => [u]
  | u, _, .cons _ _ p => u :: vertices p

def edges [DecidableEq E] : {u v : V} → Walk N u v → Finset E
  | _, _, .nil _ => ∅
  | _, _, .cons e _ p => insert e (edges p)

def IsPath (p : Walk N u v) : Prop := p.vertices.Nodup

end Walk

variable [DecidableEq E]

/-- Ordinary walk connectivity. Loop erasure below supplies simple paths. -/
def Spans (N : Incidence V E) (S : Finset E) : Prop :=
  ∀ u v, ∃ p : Walk N u v, p.edges ⊆ S

/-- Every simple cycle has one label.  It is enough to present the cycle as a
closing edge and a simple path that avoids that edge. -/
def CycleRespecting (N : Incidence V E) (label : E → B) : Prop :=
  ∀ e (p : Walk N (N.tail e) (N.head e)), p.IsPath → e ∉ p.edges →
    ∀ f ∈ p.edges, label f = label e

variable [DecidableEq B] [DecidableEq C]

def piece (S : Finset E) (label : E → B) (b : B) : Finset E :=
  S.filter (fun e => label e = b)

def changes (N : Incidence V E) (S : Finset E) (x : V → C) : Finset E :=
  S.filter (fun e => x (N.tail e) ≠ x (N.head e))

def score (N : Incidence V E) (S : Finset E) (x : V → C) : ℕ :=
  (changes N S x).card

def localScore (N : Incidence V E) (S : Finset E) (label : E → B)
    (b : B) (x : V → C) : ℕ := score N (piece S label b) x

/-- A feasible coloring can constrain any vertices, and can allow multiple
states.  A wildcard leaf allows every state; unobserved internal vertices do too. -/
def Colorings (allowed : V → Set C) := {x : V → C // ∀ v, x v ∈ allowed v}

noncomputable def minimum {A : Type*} [Nonempty A] (f : A → ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ a : A, f a = n from ⟨f (Classical.choice inferInstance),
    Classical.choice inferInstance, rfl⟩)

noncomputable def parsimony (N : Incidence V E) (S : Finset E)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] : ℕ :=
  minimum (fun x : Colorings allowed => score N S x.val)

def Members (family : Finset (Finset E)) := {S : Finset E // S ∈ family}

noncomputable def softScore (N : Incidence V E) (family : Finset (Finset E))
    (allowed : V → Set C) [Nonempty (Members family)]
    [Nonempty (Colorings allowed)] : ℕ :=
  minimum (fun z : Members family × Colorings allowed => score N z.1.val z.2.val)

noncomputable def alignmentScore {I : Type*} [Fintype I]
    (N : Incidence V E) (S : Finset E) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  ∑ i, weight i * parsimony N S (allowed i)

noncomputable def independentScore {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  ∑ i, weight i * softScore N family (allowed i)

noncomputable def commonScore {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) : ℕ :=
  minimum (fun S : Members family => alignmentScore N S.val allowed weight)

/-- Exactly one incoming edge is selected at each nonroot vertex. -/
def SelectsParents (N : Incidence V E) (root : V) (S : Finset E) : Prop :=
  (∀ e ∈ S, N.head e ≠ root) ∧
  (∀ v, v ≠ root → ∃ e ∈ S, N.head e = v) ∧
  (∀ e ∈ S, ∀ f ∈ S, N.head e = N.head f → e = f)

noncomputable def incoming [Fintype E] (N : Incidence V E) (v : V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => N.head e = v)

noncomputable def reticulations [Fintype V] [Fintype E] (N : Incidence V E) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 2 ≤ (incoming N v).card)

noncomputable def pieceReticulations [Fintype V] [Fintype E]
    (N : Incidence V E) (label : E → B) (b : B) : Finset V := by
  classical
  exact reticulations N ∩ (piece Finset.univ label b).image N.head

end BlockParsimony

namespace BlockParsimony

inductive FanVertex (q : ℕ)
  | left | right
  | middle (i : Fin q)
  | zero (i : Fin q)
  | one (i : Fin q)
  deriving DecidableEq, Fintype

inductive FanEdge (q : ℕ)
  | left (i : Fin q)
  | right (i : Fin q)
  | zero (i : Fin q)
  | one (i : Fin q)
  deriving DecidableEq, Fintype

def fan (q : ℕ) : Incidence (FanVertex q) (FanEdge q) where
  tail e := match e with
    | .left _ => .left
    | .right i => .middle i
    | .zero i => .middle i
    | .one _ => .right
  head e := match e with
    | .left i => .middle i
    | .right _ => .right
    | .zero i => .zero i
    | .one i => .one i

def fanIndex {q : ℕ} : FanEdge q → Fin q
  | .left i | .right i | .zero i | .one i => i

noncomputable def fanGoodEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) := by
  classical
  exact Finset.univ.filter (fun e => match e with | .right i => i = i₀ | _ => True)

noncomputable def fanBadEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) := by
  classical
  exact Finset.univ.filter (fun e => match e with | .left i => i = i₀ | _ => True)

def fanAllowed {q : ℕ} : FanVertex q → Set Bool
  | .zero _ => {false}
  | .one _ => {true}
  | _ => Set.univ

def fanGoodColor {q : ℕ} : FanVertex q → Bool
  | .right | .one _ => true
  | _ => false

def fanBadColor {q : ℕ} : FanVertex q → Bool
  | .one _ => true
  | _ => false

def fanPairPath {q : ℕ} (i : Fin q) : Walk (fan q) (.zero i) (.one i) :=
  .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
    (.cons (.right i) (Or.inl ⟨rfl, rfl⟩)
      (.cons (.one i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.one i))))

def fanGoodRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .left
  | .left => .nil (FanVertex.left : FanVertex q)
  | .middle i => .cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q))
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q)))
  | .right => .cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q)))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
        (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q))))

def fanBadRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .right
  | .right => .nil (FanVertex.right : FanVertex q)
  | .middle i => .cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q))
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q)))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q))
  | .left => .cons (.left i₀) (Or.inl ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q)))

end BlockParsimony

namespace BlockParsimonyChallenge
open BlockParsimony
open scoped BigOperators
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]
variable {N : Incidence V E} {S T : Finset E} {label : E → B}

theorem walk_loop_erasure {u v : V} (p : Walk N u v) :
    ∃ q : Walk N u v, q.IsPath ∧ q.edges ⊆ p.edges := by
  sorry

theorem edge_connected_in_piece (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (e : E) :
    ∃ p : Walk N (N.tail e) (N.head e), p.edges ⊆ piece S label (label e) := by
  sorry

theorem lift_piece_walk (hspan : Spans N S) (hcycle : CycleRespecting N label)
    {u v : V} (p : Walk N u v) (b : B)
    (hp : ∀ e ∈ p.edges, label e = b) :
    ∃ q : Walk N u v, q.edges ⊆ piece S label b := by
  sorry

theorem zero_piece_transfer (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (b : B)
    (hzero : localScore N S label b x = 0) : localScore N T label b x = 0 := by
  sorry

theorem local_exchange_bound (x : V → C) (b : B) :
    localScore N T label b x ≤
      localScore N S label b x + (piece (T \ S) label b).card := by
  sorry

theorem piecewise_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (budget : B → ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ budget b) :
    score N T x ≤ ∑ b, (budget b + 1) * localScore N S label b x := by
  sorry

theorem coloring_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (k : ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ k) :
    score N T x ≤ (k + 1) * score N S x := by
  sorry

theorem complement_card [Fintype E] (label : E → B) (S : Finset E) (b : B) :
    (piece (Finset.univ \ S) label b).card + (piece S label b).card =
      (piece Finset.univ label b).card := by
  sorry

theorem soft_interval [Fintype B] (N : Incidence V E) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : T ∈ family) (label : E → B)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    softScore N family allowed ≤ parsimony N T allowed ∧
      parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  sorry

theorem alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤
      (k + 1) * independentScore N family allowed weight := by
  sorry

theorem independent_le_common {I : Type*} [Fintype I]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (allowed : I → V → Set C) [∀ i, Nonempty (Colorings (allowed i))]
    (weight : I → ℕ) :
    independentScore N family allowed weight ≤ commonScore N family allowed weight := by
  sorry

theorem common_alignment_ratio {I : Type*} [Fintype I] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (allowed : I → V → Set C)
    [∀ i, Nonempty (Colorings (allowed i))] (weight : I → ℕ) (k : ℕ)
    (hbudget : ∀ S ∈ family, ∀ b, (piece (T \ S) label b).card ≤ k) :
    alignmentScore N T allowed weight ≤ (k + 1) * commonScore N family allowed weight := by
  sorry

theorem spanning_tree_complement_card {W : Type*} [Fintype W] [DecidableEq W]
    (G S : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    (hsub : S ≤ G) (htree : S.IsTree) :
    (G.edgeFinset \ S.edgeFinset).card + Fintype.card W = G.edgeFinset.card + 1 := by
  sorry

theorem graph_exchange_budget {W : Type*} [Fintype W] [DecidableEq W]
    (G S T : SimpleGraph W) [Fintype G.edgeSet] [Fintype S.edgeSet]
    [Fintype T.edgeSet] (hS : S ≤ G) (hT : T ≤ G) (htree : S.IsTree)
    (k : ℕ) (hrank : G.edgeFinset.card + 1 ≤ Fintype.card W + k) :
    (T.edgeFinset \ S.edgeFinset).card ≤ k := by
  sorry

theorem certified_block_soft_ratio [Fintype E] [Fintype B]
    (N : Incidence V E) (family : Finset (Finset E)) [Nonempty (Members family)]
    (T : Finset E) (label : E → B) (vertices : B → ℕ)
    (hspan : ∀ S ∈ family, Spans N S) (hcycle : CycleRespecting N label)
    (htrees : ∀ S ∈ family, ∀ b, (piece S label b).card + 1 = vertices b)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hrank : ∀ b, (piece Finset.univ label b).card + 1 ≤ vertices b + k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  sorry

theorem switching_piece_budget [Fintype V] [Fintype E]
    (N : Incidence V E) (root : V) (S T : Finset E)
    (hS : SelectsParents N root S) (hT : SelectsParents N root T)
    (label : E → B) (b : B) :
    (piece (T \ S) label b).card ≤ (pieceReticulations N label b).card := by
  sorry

theorem switching_soft_ratio [Fintype V] [Fintype E] [Fintype B]
    (N : Incidence V E) (root : V) (family : Finset (Finset E))
    [Nonempty (Members family)] (T : Finset E) (hT : SelectsParents N root T)
    (label : E → B) (hspan : ∀ S ∈ family, Spans N S)
    (hcycle : CycleRespecting N label) (hchoices : ∀ S ∈ family, SelectsParents N root S)
    (allowed : V → Set C) [Nonempty (Colorings allowed)] (k : ℕ)
    (hk : ∀ b, (pieceReticulations N label b).card ≤ k) :
    parsimony N T allowed ≤ (k + 1) * softScore N family allowed := by
  sorry

theorem fan_good_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanGoodEdges i₀) := by
  sorry

theorem fan_bad_spans {q : ℕ} (i₀ : Fin q) : Spans (fan q) (fanBadEdges i₀) := by
  sorry

theorem fan_exact_scores {q : ℕ} (i₀ : Fin q)
    [Nonempty (Colorings (fanAllowed (q := q)))] :
    parsimony (fan q) (fanGoodEdges i₀) fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed = q := by
  sorry

theorem fan_sharp_family {q : ℕ} (i₀ : Fin q) (family : Finset (Finset (FanEdge q)))
    [Nonempty (Members family)] [Nonempty (Colorings (fanAllowed (q := q)))]
    (hspan : ∀ S ∈ family, Spans (fan q) S) (hgood : fanGoodEdges i₀ ∈ family) :
    softScore (fan q) family fanAllowed = 1 ∧
      parsimony (fan q) (fanBadEdges i₀) fanAllowed =
        q * softScore (fan q) family fanAllowed := by
  sorry

end BlockParsimonyChallenge
