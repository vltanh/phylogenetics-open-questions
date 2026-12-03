module
public import Mathlib

/-! Full split sides are oriented away from the anchor. Partial input splits
retain both sides to allow for missing taxa. Root vertex zero, a formal label,
denotes the anchor's neighbour in an unrooted tree. -/
@[expose] public noncomputable section
namespace MinimalParents
open Classical
open scoped Classical BigOperators

abbrev Taxon (n : ℕ) := Fin n
abbrev Side (n : ℕ) := Finset (Taxon n)
abbrev System (n : ℕ) := Finset (Side n)
abbrev Inputs (n s : ℕ) := Fin s → Side n × Side n
abbrev Vertex (s : ℕ) := Fin (s+1)

def properInputs {n s : ℕ} (p : Inputs n s) : Prop :=
  (∀ j, Disjoint (p j).1 (p j).2 ∧ 2 ≤ (p j).1.card ∧ 2 ≤ (p j).2.card) ∧
  (∀ i j, (p i = p j ∨ p i = ((p j).2, (p j).1)) → i = j)

def topology {n : ℕ} (a : Taxon n) (t : System n) : Prop :=
  (∀ c ∈ t, a ∉ c ∧ 2 ≤ c.card ∧ 2 ≤ (Finset.univ \ c).card) ∧
  (∀ c ∈ t, ∀ d ∈ t, c ⊆ d ∨ d ⊆ c ∨ Disjoint c d)

def matches {n : ℕ} (c : Side n) (p : Side n × Side n) : Prop :=
  (p.1 ⊆ c ∧ Disjoint p.2 c) ∨ (p.2 ⊆ c ∧ Disjoint p.1 c)

def displays {n s : ℕ} (p : Inputs n s) (t : System n) : Prop :=
  ∀ j, ∃ c ∈ t, matches c (p j)

def minimal {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n) : Prop :=
  topology a t ∧ displays p t ∧ ∀ u : System n, u ⊂ t → ¬ displays p u

def sole {n s : ℕ} (p : Inputs n s) (t : System n) (c : Side n) (j : Fin s) : Prop :=
  matches c (p j) ∧ ∀ d ∈ t, matches d (p j) → c = d

structure Frame (s : ℕ) where
  vertices : Finset (Vertex s)
  pred : Vertex s → Vertex s
  ends : Fin s → Vertex s × Vertex s
  deriving Fintype, DecidableEq

def below {s : ℕ} (g : Frame s) (child x : Vertex s) : Prop :=
  ∃ i : ℕ, i ≤ s ∧ (g.pred^[i]) x = child

def cuts {s : ℕ} (g : Frame s) (child u v : Vertex s) : Prop :=
  ¬ (below g child u ↔ below g child v)

def edgeSet {s : ℕ} (g : Frame s) : Finset (Vertex s) := g.vertices.erase 0

def pathEdges {s : ℕ} (g : Frame s) (u v : Vertex s) : Finset (Vertex s) :=
  (edgeSet g).filter (fun c => cuts g c u v)

def singlePath {s : ℕ} (g : Frame s) (j : Fin s) (c : Vertex s) : Prop :=
  pathEdges g (g.ends j).1 (g.ends j).2 = {c}

def goodFrame {s : ℕ} (g : Frame s) : Prop :=
  0 ∈ g.vertices ∧ g.pred 0 = 0 ∧
  (∀ c ∉ g.vertices, g.pred c = 0) ∧
  (∀ c ∈ g.vertices, g.pred c ∈ g.vertices ∧ (g.pred^[s]) c = 0) ∧
  (∀ j, (g.ends j).1 ∈ g.vertices ∧ (g.ends j).2 ∈ g.vertices ∧
    (g.ends j).1 ≠ (g.ends j).2) ∧
  (∀ j, j.succ ∈ g.vertices → singlePath g j j.succ) ∧
  (∀ j i, i.succ ∈ g.vertices → singlePath g j i.succ → i ≤ j)

/-- Edge cuts characterize membership in the unique u--v path. -/
def onPath {s : ℕ} (g : Frame s) (u v z : Vertex s) : Prop :=
  ∀ c ∈ edgeSet g, ¬ cuts g c u v → ¬ cuts g c u z

def hullHit {n s : ℕ} (g : Frame s) (f : Taxon n → Vertex s)
    (side : Side n) (tip : Vertex s) : Prop :=
  ∃ x ∈ side, ∃ y ∈ side, onPath g (f x) (f y) tip

/-- A location lies on the tip's side of the first path edge precisely when
it is on the tip's side of every edge separating the two ends. -/
def sameEnd {s : ℕ} (g : Frame s) (tip far loc : Vertex s) : Prop :=
  ∀ c ∈ pathEdges g tip far, ¬ cuts g c tip loc

def allowed {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s)
    (x : Taxon n) (loc : Vertex s) : Prop :=
  loc ∈ g.vertices ∧ (x = a → loc = 0) ∧
    ∀ j, (x ∈ (p j).1 → sameEnd g (g.ends j).1 (g.ends j).2 loc) ∧
         (x ∈ (p j).2 → sameEnd g (g.ends j).2 (g.ends j).1 loc)

abbrev Encoding (n s : ℕ) := Frame s × (Taxon n → Vertex s)

def accepted {n s : ℕ} (a : Taxon n) (p : Inputs n s) (e : Encoding n s) : Prop :=
  goodFrame e.1 ∧ (∀ x, allowed a p e.1 x (e.2 x)) ∧
  ∀ j, hullHit e.1 e.2 (p j).1 (e.1.ends j).1 ∧ hullHit e.1 e.2 (p j).2 (e.1.ends j).2

def decode {n s : ℕ} (e : Encoding n s) : System n :=
  (edgeSet e.1).image (fun c => Finset.univ.filter (fun x => below e.1 c (e.2 x)))

inductive Seen (s : ℕ) where
  | empty | one (previous : Vertex s) | done
  deriving DecidableEq

/-- A representative location suffices to identify its component after deleting tip. -/
def update {s : ℕ} (g : Frame s) (tip loc : Vertex s) : Seen s → Seen s
  | .empty => if loc = tip then .done else .one loc
  | .one prev => if onPath g prev loc tip then .done else .one prev
  | .done => .done

abbrev HullState (s : ℕ) := Fin s → Seen s × Seen s

def step {n s : ℕ} (p : Inputs n s) (g : Frame s) (h : HullState s)
    (x : Taxon n) (loc : Vertex s) : HullState s :=
  fun j =>
    (if x ∈ (p j).1 then update g (g.ends j).1 loc (h j).1 else (h j).1,
     if x ∈ (p j).2 then update g (g.ends j).2 loc (h j).2 else (h j).2)

def completions {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s) :
    List (Taxon n) → HullState s → ℕ
  | [], h => if ∀ j, h j = (.done, .done) then 1 else 0
  | x :: xs, h => ∑ loc ∈ g.vertices, if allowed a p g x loc then
      completions a p g xs (step p g h x loc) else 0

def countParents {n s : ℕ} (a : Taxon n) (p : Inputs n s) : ℕ :=
  ∑ g : Frame s, if goodFrame g then
    completions a p g (List.ofFn id) (fun _ => (.empty, .empty)) else 0

end MinimalParents

namespace MinimalParentsChallenge
open MinimalParents
open scoped Classical

/-- Lemma 1, including every proper contraction of the split system. -/
theorem privateCriterion {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n) :
    minimal a p t ↔ topology a t ∧ displays p t ∧ ∀ c ∈ t, ∃ j, sole p t c j := by
  sorry

/-- Lemma 1, the number of internal edges is at most the number of partial splits. -/
theorem edgeBound {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n)
    (h : minimal a p t) : t.card ≤ s := by
  sorry

/-- Theorem 2, validity is equivalent to possession of a unique labelled encoding.
The second conjunct gives global uniqueness among accepted encodings. -/
theorem canonical {n s : ℕ} (a : Taxon n) (p : Inputs n s) (hp : properInputs p)
    (t : System n) :
    (minimal a p t ↔ ∃ e : Encoding n s, accepted a p e ∧ decode e = t) ∧
    (∀ e f : Encoding n s, accepted a p e → accepted a p f →
      decode e = t → decode f = t → e = f) := by
  sorry

/-- Theorem 3, suffix recursion summed over frames counts distinct minimal trees. -/
theorem exactCount {n s : ℕ} (a : Taxon n) (p : Inputs n s) (hp : properInputs p) :
    countParents a p = (Finset.univ.filter (fun t : System n => minimal a p t)).card := by
  sorry

end MinimalParentsChallenge
