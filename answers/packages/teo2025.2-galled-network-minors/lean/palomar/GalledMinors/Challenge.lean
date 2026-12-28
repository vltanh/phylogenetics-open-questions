import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.DeriveFintype

-- BEGIN SHARED DEFINITIONS
namespace GalledMinors

/-- Exactly one neighbor, expressed without a cardinality convention. -/
def One {V : Type*} (R : V → V → Prop) (v : V) : Prop :=
  ∃ a, ∀ w, R v w ↔ w = a

/-- Exactly two distinct neighbors. -/
def Two {V : Type*} (R : V → V → Prop) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ w, R v w ↔ w = a ∨ w = b

def Leaf {V : Type*} (A : V → V → Prop) (v : V) : Prop := ∀ w, ¬ A v w

def Hybrid {V : Type*} (A : V → V → Prop) (v : V) : Prop := Two (fun a b => A b a) v

/-- The usual rooted binary phylogenetic-network degree conditions, with acyclicity
and reachability from the root. Leaves can be labelled bijectively by themselves. -/
structure BinaryNetwork {V : Type*} (A : V → V → Prop) (root : V) : Prop where
  acyclic : ∀ v, ¬ Relation.TransGen A v v
  reachable : ∀ v, Relation.ReflTransGen A root v
  root_in : ∀ v, ¬ A v root
  root_out : Two A root
  other_degrees : ∀ v, v ≠ root →
    (One (fun a b => A b a) v ∧ (Leaf A v ∨ Two A v)) ∨
    (Hybrid A v ∧ One A v)

def TreeChild {V : Type*} (A : V → V → Prop) : Prop :=
  ∀ v, ¬ Leaf A v → ∃ w, A v w ∧ ¬ Hybrid A w

/-- Tree arcs increase time; arcs into reticulations preserve time. -/
def Temporal {V : Type*} (A : V → V → Prop) : Prop :=
  ∃ t : V → ℕ, ∀ u v, A u v →
    (Hybrid A v → t u = t v) ∧ (¬ Hybrid A v → t u < t v)

/-- A temporal assignment with every leaf at one common time. -/
def ContemporaneousTemporal {V : Type*} (A : V → V → Prop) : Prop :=
  ∃ t : V → ℕ, ∃ height : ℕ,
    (∀ u v, A u v → (Hybrid A v → t u = t v) ∧ (¬ Hybrid A v → t u < t v)) ∧
    (∀ v, Leaf A v → t v = height)

def Undirected {V : Type*} (A : V → V → Prop) (u v : V) : Prop := A u v ∨ A v u

def Moral {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ (Undirected A u v ∨ ∃ w, A u w ∧ A v w)

/-- Undirected tree edges, excluding the named reticulation. -/
def TreeEdgeAvoid {V : Type*} (A : V → V → Prop) (r u v : V) : Prop :=
  u ≠ r ∧ v ≠ r ∧ ((A u v ∧ ¬ Hybrid A v) ∨ (A v u ∧ ¬ Hybrid A u))

/-- The two parents of each reticulation are joined by tree edges away from it.
Equivalently, its two incoming arcs complete a cycle with no other reticulation arcs.
Connectedness may be expressed by walks: deleting repetitions gives the cycle. -/
def Galled {V : Type*} (A : V → V → Prop) : Prop :=
  ∀ r, Hybrid A r → ∀ p q, A p r → A q r → p ≠ q →
    Relation.ReflTransGen (TreeEdgeAvoid A r) p q

def ConnectedWithin {V : Type*} (R : V → V → Prop) (B : Set V) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B,
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ R a b) u v

/-- The standard branch-set certificate for a complete graph minor. -/
structure CliqueMinor {V : Type*} (R : V → V → Prop) (n : ℕ) where
  branch : Fin n → Set V
  nonempty : ∀ i, (branch i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  connected : ∀ i, ConnectedWithin R (branch i)
  touching : ∀ i j, i ≠ j → ∃ u ∈ branch i, ∃ v ∈ branch j, R u v

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Incidence (n : ℕ) := Fin n × (Fin n × Fin 2)
def slots (n : ℕ) : ℕ := n * (n * 2)

def serial (n : ℕ) : Incidence n ≃ Fin (slots n) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv

inductive Vertex (n : ℕ) where
  | spine : Fin (slots n) → Vertex n
  | port : Incidence n → Vertex n
  | bud : Incidence n → Vertex n
  | hybrid : Pair n → Vertex n
  | tip : Pair n → Vertex n
  | tail : Vertex n
  deriving DecidableEq, Fintype

def leftPort {n : ℕ} (h : Pair n) : Incidence n := (h.1, h.2, 0)
def rightPort {n : ℕ} (h : Pair n) : Incidence n := (h.2, h.1, 1)

def target {n : ℕ} (p : Incidence n) : Pair n :=
  if p.2.2 = 0 then (p.1, p.2.1) else (p.2.1, p.1)

/-- A caterpillar backbone, a side port with a pendant leaf for each incidence,
and one leaf-child reticulation for each ordered pair. -/
def Arc {n : ℕ} : Vertex n → Vertex n → Prop
  | .spine k, .spine l => k.val + 1 = l.val
  | .spine k, .port p => k = serial n p
  | .spine k, .tail => k.val + 1 = slots n
  | .port p, .bud q => p = q
  | .port p, .hybrid h => target p = h
  | .hybrid h, .tip j => h = j
  | _, _ => False

instance {n : ℕ} : DecidableRel (@Arc n) := by
  intro a b
  cases a <;> cases b <;> simp only [Arc] <;> infer_instance

def root (n : ℕ) (hn : 0 < n) : Vertex n :=
  .spine ⟨0, by dsimp [slots]; positivity⟩

/-- Rank witnessing strict acyclicity (different from the temporal assignment). -/
def rank {n : ℕ} : Vertex n → ℕ
  | .spine k => k.val
  | .port _ => slots n
  | .hybrid _ => slots n + 1
  | .bud _ => slots n + 2
  | .tip _ => slots n + 2
  | .tail => slots n

def time {n : ℕ} : Vertex n → ℕ
  | .spine k => k.val
  | .port _ => slots n
  | .hybrid _ => slots n
  | .bud _ => slots n + 1
  | .tip _ => slots n + 1
  | .tail => slots n + 1

/-- Branch i contains its backbone segment and ports, plus hybrids (i,j).
The latter are needed only before moralization. -/
def branch {n : ℕ} (i : Fin n) : Set (Vertex n) := {v | match v with
  | .spine k => ((serial n).symm k).1 = i
  | .port p => p.1 = i
  | .hybrid h => h.1 = i
  | _ => False}

end GalledMinors
-- END SHARED DEFINITIONS

namespace GalledMinorsChallenge
open GalledMinors

theorem arbitrary_clique_minors (n : ℕ) (hn : 0 < n) :
    BinaryNetwork (@Arc n) (root n hn) ∧ TreeChild (@Arc n) ∧ Temporal (@Arc n) ∧
    ContemporaneousTemporal (@Arc n) ∧ Galled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    Nonempty (CliqueMinor (Undirected (@Arc n)) n) ∧
    Nonempty (CliqueMinor (Moral (@Arc n)) n) :=
  by sorry

theorem no_hybrid_ancestor {n : ℕ} (r s : Vertex n)
    (hr : Hybrid Arc r) (hs : Hybrid Arc s) :
    ¬ Relation.TransGen Arc r s :=
  by sorry

end GalledMinorsChallenge
