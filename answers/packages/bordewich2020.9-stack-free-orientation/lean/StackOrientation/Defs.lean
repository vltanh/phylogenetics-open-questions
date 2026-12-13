module
public import Mathlib
@[expose] public noncomputable section

namespace StackOrientation

abbrev Arc := ℕ × ℕ
def edge (u v : ℕ) : Arc := (min u v, max u v)

structure Graph where
  vertices : Finset ℕ
  edges : Finset Arc

def adj (G : Graph) (v : ℕ) : Finset ℕ :=
  G.vertices.filter fun w => edge v w ∈ G.edges

def leaves (G : Graph) : Finset ℕ := G.vertices.filter fun v => (adj G v).card = 1

def ConnectedOn (G : Graph) (U : Finset ℕ) : Prop :=
  U.Nonempty ∧ ∀ S : Finset ℕ, S ⊆ U → S.Nonempty → S ≠ U →
    ∃ u ∈ S, ∃ v ∈ U, v ∉ S ∧ edge u v ∈ G.edges

def Binary (G : Graph) : Prop :=
  (∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2) ∧
  ConnectedOn G G.vertices ∧ (leaves G).Nonempty ∧
  ∀ v ∈ G.vertices, (adj G v).card = 1 ∨ (adj G v).card = 3

def split (G : Graph) (e : Arc) (r : ℕ) : Graph where
  vertices := insert r G.vertices
  edges := insert (edge e.1 r) (insert (edge e.2 r) (G.edges.erase e))

def parents (A : Finset Arc) (v : ℕ) : Finset ℕ :=
  (A.filter fun e => e.2 = v).image Prod.fst

def allowed (G : Graph) (r v i : ℕ) : Prop :=
  if v = r then i = 0 else if v ∈ leaves G then i = 1 else i = 1 ∨ i = 2

def oriented (H : Graph) (r : ℕ) (A : Finset Arc) : Prop :=
  (∀ a ∈ A, edge a.1 a.2 ∈ H.edges) ∧
  (∀ e ∈ H.edges, ((e.1,e.2) ∈ A ∨ (e.2,e.1) ∈ A) ∧
      ¬ ((e.1,e.2) ∈ A ∧ (e.2,e.1) ∈ A)) ∧
  (∀ v ∈ H.vertices, allowed H r v (parents A v).card) ∧
  ∃ h : ℕ → ℕ, ∀ a ∈ A, h a.1 < h a.2

def «stacks» (A : Finset Arc) : ℕ :=
  (A.filter fun a => (parents A a.1).card = 2 ∧ (parents A a.2).card = 2).card

def reticLeaves (H : Graph) (A : Finset Arc) : ℕ :=
  (A.filter fun a => (parents A a.1).card = 2 ∧ a.2 ∈ leaves H).card

def Ideal (A : Finset Arc) (P : Finset ℕ) : Prop :=
  ∀ a ∈ A, a.2 ∈ P → a.1 ∈ P

def cut (A : Finset Arc) (P : Finset ℕ) : ℕ :=
  (A.filter fun a => a.1 ∈ P ∧ a.2 ∉ P).card

def TwoConnected (G : Graph) (U : Finset ℕ) : Prop :=
  U ⊆ G.vertices ∧ 3 ≤ U.card ∧ ConnectedOn G U ∧
    ∀ u ∈ U, ConnectedOn G (U.erase u)

def cycleRank (G : Graph) (U : Finset ℕ) : ℕ :=
  (G.edges.filter fun e => e.1 ∈ U ∧ e.2 ∈ U).card + 1 - U.card

def HasLevel (G : Graph) (k : ℕ) : Prop :=
  (∀ U, TwoConnected G U → cycleRank G U ≤ k) ∧
  (k = 0 ∨ ∃ U, TwoConnected G U ∧ cycleRank G U = k)

structure Decomp where
  count : ℕ
  bag : ℕ → Finset ℕ
  parent : ℕ → ℕ
  owner : Arc → ℕ

/-- Nodes are numbered with ancestors first. If a vertex in bag i occurs in an
earlier bag, its parent bag must contain it. This is running intersection. -/
def Valid (H : Graph) (T : Decomp) : Prop :=
  0 < T.count ∧ (∀ i < T.count, 0 < i → T.parent i < i) ∧
  (∀ i < T.count, T.bag i ⊆ H.vertices) ∧
  (∀ v ∈ H.vertices, ∃ i < T.count, v ∈ T.bag i) ∧
  (∀ e ∈ H.edges, T.owner e < T.count ∧
    e.1 ∈ T.bag (T.owner e) ∧ e.2 ∈ T.bag (T.owner e)) ∧
  ∀ i < T.count, ∀ j < i, T.bag i ∩ T.bag j ⊆ T.bag (T.parent i)

def WidthLE (T : Decomp) (k : ℕ) : Prop := ∀ i < T.count, (T.bag i).card ≤ k+1

def PathShape (T : Decomp) : Prop := ∀ i < T.count, 0 < i → T.parent i = i-1

abbrev State := List (ℕ × Finset ℕ)
def order (s : State) : List ℕ := s.map Prod.fst
def predSet (s : State) (v : ℕ) : Finset ℕ :=
  ((s.filter fun x => x.1 == v).map Prod.snd).foldr (· ∪ ·) ∅

def Fits (H : Graph) (r : ℕ) (B : Finset ℕ) (s : State) : Prop :=
  (order s).Nodup ∧ (order s).toFinset = B ∧
  ∀ v ∈ B, predSet s v ⊆ adj H v ∧ allowed H r v (predSet s v).card ∧
    ∀ u ∈ B ∩ adj H v, u ∈ predSet s v ↔ (order s).idxOf u < (order s).idxOf v

def restrict (s : State) (B : Finset ℕ) : State := s.filter fun x => x.1 ∈ B

def Agree (T : Decomp) (i j : ℕ) (s t : State) : Prop :=
  restrict s (T.bag i ∩ T.bag j) = restrict t (T.bag i ∩ T.bag j)

def charge (H : Graph) (T : Decomp) (i : ℕ) (s : State) : ℕ :=
  (H.edges.filter fun e => T.owner e = i ∧
    (predSet s e.1).card = 2 ∧ (predSet s e.2).card = 2).card

def Compatible (H : Graph) (r : ℕ) (T : Decomp) (S : ℕ → State) : Prop :=
  (∀ i < T.count, Fits H r (T.bag i) (S i)) ∧
  ∀ i < T.count, 0 < i → Agree T i (T.parent i) (S i) (S (T.parent i))

def familyCost (H : Graph) (T : Decomp) (S : ℕ → State) : ℕ :=
  ∑ i ∈ Finset.range T.count, charge H T i (S i)

def children (T : Decomp) (i : ℕ) : Finset ℕ :=
  (Finset.range T.count).filter fun j => 0 < j ∧ T.parent j = i

/-- Exact-cost form of the min-plus recurrence. A finite table can store just
the minimum per separator, because all child contributions are additive. -/
def TableReach (H : Graph) (r : ℕ) (T : Decomp) : ℕ → ℕ → State → ℕ → Prop
  | 0, i, s, c => Fits H r (T.bag i) s ∧ children T i = ∅ ∧ c = charge H T i s
  | h+1, i, s, c => Fits H r (T.bag i) s ∧
      ∃ (S : ℕ → State) (d : ℕ → ℕ),
        (∀ j ∈ children T i, Agree T i j s (S j) ∧ TableReach H r T h j (S j) (d j)) ∧
        c = charge H T i s + ∑ j ∈ children T i, d j

def Admits (G : Graph) (r s : ℕ) : Prop :=
  ∃ e ∈ G.edges, ∃ A, oriented (split G e r) r A ∧ «stacks» A ≤ s

end StackOrientation
