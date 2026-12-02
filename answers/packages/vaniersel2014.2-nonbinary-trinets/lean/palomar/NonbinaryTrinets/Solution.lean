import Mathlib

namespace NonbinaryTrinetsChallenge

noncomputable section

structure Digraph (V : Type) where
  vertices : Finset V
  arcs : Finset (V × V)
  root : V

structure Network (V L : Type) extends Digraph V where
  labels : Finset L
  leaf : L → V

variable {V L : Type} [DecidableEq V] [DecidableEq L]

inductive Walk (edge : V → V → Prop) : V → V → List V → Prop
  | singleton (v : V) : Walk edge v v [v]
  | extend {u v w : V} {tail : List V} :
      edge u v → Walk edge v w tail → Walk edge u w (u :: tail)

def Edge (G : Digraph V) (u v : V) : Prop := (u, v) ∈ G.arcs

def Reach (G : Digraph V) (u v : V) : Prop :=
  ∃ path, Walk (Edge G) u v path

def Dominates (G : Digraph V) (d v : V) : Prop :=
  ∀ path, Walk (Edge G) G.root v path → d ∈ path

def LSA (N : Network V L) (S : Finset L) (r : V) : Prop :=
  r ∈ N.vertices ∧
  (∀ x ∈ S, Dominates N.toDigraph r (N.leaf x)) ∧
  ∀ p ∈ N.vertices, (∀ x ∈ S, Dominates N.toDigraph p (N.leaf x)) →
    Reach N.toDigraph p r

def indegree (G : Digraph V) (v : V) : ℕ :=
  (G.arcs.filter fun e => e.2 = v).card

def outdegree (G : Digraph V) (v : V) : ℕ :=
  (G.arcs.filter fun e => e.1 = v).card

def Iso {W : Type} [DecidableEq W] (N : Network V L) (M : Network W L) : Prop :=
  N.labels = M.labels ∧ N.root ∈ N.vertices ∧ M.root ∈ M.vertices ∧
  (∀ x ∈ N.labels, N.leaf x ∈ N.vertices ∧ M.leaf x ∈ M.vertices) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∀ e ∈ M.arcs, e.1 ∈ M.vertices ∧ e.2 ∈ M.vertices) ∧
  ∃ f : {v // v ∈ N.vertices} ≃ {w // w ∈ M.vertices},
    (∀ u v, (u.val, v.val) ∈ N.arcs ↔ ((f u).val, (f v).val) ∈ M.arcs) ∧
    (∀ u, u.val = N.root → (f u).val = M.root) ∧
    ∀ x ∈ N.labels, ∀ u, u.val = N.leaf x → (f u).val = M.leaf x

def hull (N : Network V L) (S : Finset L) (r : V) : Digraph V := by
  classical
  let keep := N.vertices.filter fun v => Reach N.toDigraph r v ∧
    ∃ x ∈ S, Reach N.toDigraph v (N.leaf x)
  exact ⟨keep, N.arcs.filter (fun e => e.1 ∈ keep ∧ e.2 ∈ keep), r⟩

def Normal (G : Digraph V) : Prop :=
  outdegree G G.root ≠ 1 ∧ ∀ v ∈ G.vertices, indegree G v = 1 → outdegree G v ≠ 1

def CleanupStep (G H : Digraph V) : Prop :=
  (∃ c, outdegree G G.root = 1 ∧ (G.root, c) ∈ G.arcs ∧
    H = ⟨G.vertices.erase G.root, G.arcs.erase (G.root, c), c⟩) ∨
  ∃ p v c, indegree G v = 1 ∧ outdegree G v = 1 ∧
    (p, v) ∈ G.arcs ∧ (v, c) ∈ G.arcs ∧
    H = ⟨G.vertices.erase v, insert (p, c) ((G.arcs.erase (p, v)).erase (v, c)), G.root⟩

def Restriction (N : Network V L) (S : Finset L) (M : Network V L) : Prop :=
  S ⊆ N.labels ∧ 2 ≤ S.card ∧ M.labels = S ∧
  (∀ x ∈ S, M.leaf x = N.leaf x) ∧ Normal M.toDigraph ∧
  ∃ r, LSA N S r ∧ Relation.ReflTransGen CleanupStep (hull N S r) M.toDigraph

def Normalized (N : Network V L) : Prop :=
  N.root ∈ N.vertices ∧ Set.InjOn N.leaf (↑N.labels : Set L) ∧
  (∀ x ∈ N.labels, N.leaf x ∈ N.vertices ∧ indegree N.toDigraph (N.leaf x) = 1) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices ∧ ¬ Reach N.toDigraph e.2 e.1) ∧
  (∀ v ∈ N.vertices, Reach N.toDigraph N.root v) ∧
  indegree N.toDigraph N.root = 0 ∧ 2 ≤ outdegree N.toDigraph N.root ∧
  ∀ v ∈ N.vertices, (outdegree N.toDigraph v = 0 ↔ v ∈ N.labels.image N.leaf) ∧
    (indegree N.toDigraph v = 1 → outdegree N.toDigraph v ≠ 1)

def Separated (N : Network V L) : Prop :=
  ∀ v ∈ N.vertices, 2 ≤ indegree N.toDigraph v → outdegree N.toDigraph v = 1

def TreeChild (N : Network V L) : Prop :=
  ∀ v ∈ N.vertices, outdegree N.toDigraph v ≠ 0 →
    ∃ c, (v,c) ∈ N.arcs ∧ indegree N.toDigraph c = 1

def RootRecoverable (N : Network V L) : Prop := LSA N N.labels N.root

def ArcSetWithin (G : Digraph V) (S : Finset V) : Finset (V × V) :=
  G.arcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)

def ConnectedWithin (G : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p,
    Walk (fun a b => (a,b) ∈ ArcSetWithin G S ∨ (b,a) ∈ ArcSetWithin G S) u v p

def Biconnected (G : Digraph V) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ S ⊆ G.vertices ∧ ConnectedWithin G S ∧
    ∀ v ∈ S, ConnectedWithin G (S.erase v)

def IsBlock (G : Digraph V) (S : Finset V) : Prop :=
  Biconnected G S ∧ ∀ Z, Biconnected G Z → S ⊆ Z → Z = S

def Rank (G : Digraph V) (S : Finset V) : ℕ :=
  (ArcSetWithin G S).card + 1 - S.card

def Outgoing (G : Digraph V) (S : Finset V) : Finset (V × V) :=
  G.arcs.filter (fun a => a.1 ∈ S ∧ a.2 ∉ S)

def BlockRecoverable (N : Network V L) : Prop :=
  ¬ ∃ B (e : V × V), IsBlock N.toDigraph B ∧ 3 ≤ B.card ∧
    Outgoing N.toDigraph B = {e} ∧ ∀ x ∈ N.labels, Reach N.toDigraph e.2 (N.leaf x)

def ExactLevelTwo (N : Network V L) : Prop :=
  (∀ B, IsBlock N.toDigraph B → Rank N.toDigraph B ≤ 2) ∧
    ∃ B, IsBlock N.toDigraph B ∧ Rank N.toDigraph B = 2

def Prefix (N : Network V L) (d : V) : Digraph V := by
  classical
  let keep := N.vertices.filter (fun v => Reach N.toDigraph v d)
  exact ⟨keep, ArcSetWithin N.toDigraph keep, N.root⟩

def Core (N : Network V L) (d : V) : Network V L := by
  classical
  let keep := N.vertices.filter (fun v => Reach N.toDigraph d v)
  exact ⟨⟨keep, ArcSetWithin N.toDigraph keep, d⟩, N.labels, N.leaf⟩

def SameTrinets (N M : Network V L) : Prop :=
  N.labels = M.labels ∧ ∀ Y ⊆ N.labels, Y.card = 3 →
    ∃ P Q, Restriction N Y P ∧ Restriction M Y Q ∧ Iso P Q

def port (n i : ℕ) := n + 3 * i

def stage (n i : ℕ) : Finset (ℕ × ℕ) :=
  let r := port n i
  {(r,r+1), (r,r+2), (r+1,r+2), (r+1,r+3), (r+2,r+3)}

def tower (n m : ℕ) : Network ℕ ℕ :=
  ⟨⟨Finset.range (port n m + 1),
    ((Finset.range m).biUnion (stage n)) ∪ (Finset.range n).image (fun x => (port n m,x)),
    n⟩, Finset.range n, id⟩

end

end NonbinaryTrinetsChallenge

namespace NonbinaryTrinetsChallenge

variable {V L : Type} [DecidableEq V] [DecidableEq L]

theorem lsa_core (N : Network V L) (d : V) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (lsa : LSA N N.labels d) :
    (Prefix N d).vertices ∩ (Core N d).vertices = {d} ∧
    (Prefix N d).arcs ∪ (Core N d).arcs = N.arcs ∧
    Disjoint (Prefix N d).arcs (Core N d).arcs ∧
    RootRecoverable (Core N d) ∧ SameTrinets N (Core N d) := by
  sorry

theorem tower_collision (n m : ℕ) (size : 3 ≤ n) (positive : 1 ≤ m) :
    Normalized (tower n m) ∧
    BlockRecoverable (tower n m) ∧ ExactLevelTwo (tower n m) ∧
    ¬ RootRecoverable (tower n m) ∧
    Normalized (tower n 0) ∧ BlockRecoverable (tower n 0) ∧
    TreeChild (tower n 0) ∧ SameTrinets (tower n m) (tower n 0) := by
  sorry

theorem tower_distinct (n m k : ℕ) (size : 3 ≤ n) (distinct : m ≠ k) :
    ¬ Iso (tower n m) (tower n k) := by
  sorry

theorem root_to_block (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (recoverable : RootRecoverable N) :
    BlockRecoverable N := by
  sorry

theorem separated_equivalence (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (separated : Separated N) :
    BlockRecoverable N ↔ RootRecoverable N := by
  sorry

theorem rank_of_invisible_prefix (N : Network V L) (d : V) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (lsa : LSA N N.labels d) (below_root : d ≠ N.root) :
    ∃ B, IsBlock (Prefix N d) B ∧ IsBlock N.toDigraph B ∧ 2 ≤ Rank (Prefix N d) B := by
  sorry

theorem tree_child_root (N : Network V L) (valid : Normalized N)
    (size : 3 ≤ N.labels.card) (tree_child : TreeChild N) :
    RootRecoverable N := by
  sorry


end NonbinaryTrinetsChallenge
