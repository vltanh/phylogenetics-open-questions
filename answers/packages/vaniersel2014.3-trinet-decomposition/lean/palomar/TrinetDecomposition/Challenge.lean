import Mathlib

namespace TrinetDecompositionChallenge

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

def Binary (N : Network V L) : Prop :=
  N.root ∈ N.vertices ∧ Set.InjOn N.leaf (↑N.labels : Set L) ∧
  (∀ x ∈ N.labels, N.leaf x ∈ N.vertices) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices ∧
    ¬ Reach N.toDigraph e.2 e.1) ∧
  (∀ v ∈ N.vertices, Reach N.toDigraph N.root v) ∧
  indegree N.toDigraph N.root = 0 ∧ outdegree N.toDigraph N.root = 2 ∧
  ∀ v ∈ N.vertices, v ≠ N.root →
    if v ∈ N.labels.image N.leaf then indegree N.toDigraph v = 1 ∧ outdegree N.toDigraph v = 0
    else (indegree N.toDigraph v = 1 ∧ outdegree N.toDigraph v = 2) ∨
         (indegree N.toDigraph v = 2 ∧ outdegree N.toDigraph v = 1)

def Recoverable (N : Network V L) : Prop := LSA N N.labels N.root

def Iso {W : Type} [DecidableEq W] (N : Network V L) (M : Network W L) : Prop :=
  N.labels = M.labels ∧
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

def CutArc (G : Digraph V) (e : V × V) : Prop :=
  e ∈ G.arcs ∧
  ¬ ∃ p, Walk (fun u v => (u,v) ∈ G.arcs.erase e ∨ (v,u) ∈ G.arcs.erase e) e.1 e.2 p

def IsEntry (G : Digraph V) (r : V) : Prop := r = G.root ∨ ∃ u, CutArc G (u, r)

def verticesOfBlock (G : Digraph V) (r : V) : Finset V := by
  classical
  exact G.vertices.filter fun v => ∃ p, Walk
    (fun u w => ((u,w) ∈ G.arcs ∧ ¬ CutArc G (u,w)) ∨
      ((w,u) ∈ G.arcs ∧ ¬ CutArc G (w,u))) r v p

def exits (G : Digraph V) (r : V) : Finset (V × V) := by
  classical
  exact G.arcs.filter fun e => e.1 ∈ verticesOfBlock G r ∧ e.2 ∉ verticesOfBlock G r

def below (N : Network V L) (r : V) : Finset L := by
  classical
  exact N.labels.filter fun x => Reach N.toDigraph r (N.leaf x)

def hierarchy (N : Network V L) : Finset (Finset L) := by
  classical
  exact insert N.labels ((N.arcs.filter (CutArc N.toDigraph)).image (fun e => below N e.2))

def attached (G : Digraph V) (r : V) : Digraph V :=
  ⟨verticesOfBlock G r ∪ (exits G r).image Prod.snd,
    (G.arcs.filter (fun e => e.1 ∈ verticesOfBlock G r ∧ e.2 ∈ verticesOfBlock G r)) ∪
      exits G r, r⟩

def localNetwork (N : Network V L) (r : V) : Network V (Finset L) := by
  classical
  let E := exits N.toDigraph r
  exact ⟨attached N.toDigraph r, E.image (fun e => below N e.2),
    fun s => if h : ∃ e ∈ E, below N e.2 = s then (Classical.choose h).2 else r⟩

def unaryNetwork (N : Network V L) (r : V) : Network V Unit := by
  classical
  exact ⟨attached N.toDigraph r, {()},
    fun _ => if h : ∃ e, e ∈ exits N.toDigraph r then (Classical.choose h).2 else r⟩

def TrinetTable (V L : Type) := Finset L → Option (Network V L)

def InducedTable (N : Network V L) (T : TrinetTable V L) : Prop :=
  ∀ Y, if Y ⊆ N.labels ∧ Y.card = 3 then
    ∃ R M, Restriction N Y R ∧ T Y = some M ∧ Iso R M
  else T Y = none

structure Decomposition (V L : Type) where
  clusters : Finset (Finset L)
  chains : Finset L → List (Network V Unit)
  localData : Finset L → Finset (Finset L) → Option (Network V (Finset L))

def CorrectUnary (N : Network V L) (C : Finset L) (observed : List (Network V Unit)) : Prop :=
  ∃ entries : List V, entries.Nodup ∧ entries.Pairwise (Reach N.toDigraph) ∧
    (∀ v, v ∈ entries ↔ IsEntry N.toDigraph v ∧ below N v = C ∧
      (exits N.toDigraph v).card = 1) ∧
    List.Forall₂ (fun v R => Iso (unaryNetwork N v) R) entries observed

def Correct (N : Network V L) (D : Decomposition V L) : Prop :=
  D.clusters = hierarchy N ∧
  (∀ C ∈ D.clusters, C ≠ N.labels → CorrectUnary N C (D.chains C)) ∧
  ∀ r, IsEntry N.toDigraph r → 2 ≤ (exits N.toDigraph r).card →
    ∀ Y ⊆ (localNetwork N r).labels, Y.card = min 3 (exits N.toDigraph r).card →
      ∃ R M, Restriction (localNetwork N r) Y R ∧
        D.localData (below N r) Y = some M ∧ Iso R M

end

end TrinetDecompositionChallenge

namespace TrinetDecompositionChallenge

variable {V L : Type} [DecidableEq V] [DecidableEq L]

theorem restriction_transitive (N P R : Network V L) (Y Z : Finset L)
    (binary : Binary N) (hY : Restriction N Y P) (hZ : Restriction P Z R) :
    Restriction N Z R := by
  sorry

theorem shortest_trace (N : Network V L) (T : TrinetTable V L) (C : Finset L)
    (binary : Binary N) (recoverable : Recoverable N) (complete : InducedTable N T)
    (size : 3 ≤ N.labels.card) (proper : C ∈ hierarchy N ∧ C ≠ N.labels) :
    ∃ Y M (observed : List (Network V Unit)),
      Y ⊆ N.labels ∧ Y.card = 3 ∧ (Y ∩ C).card = min 2 C.card ∧ T Y = some M ∧
      CorrectUnary M (Y ∩ C) observed ∧ CorrectUnary N C observed ∧
      ∀ Z Q (other : List (Network V Unit)), Z ⊆ N.labels → Z.card = 3 →
        (Z ∩ C).card = min 2 C.card → T Z = some Q → CorrectUnary Q (Z ∩ C) other →
        observed.length ≤ other.length ∧
          (other.length ≤ observed.length → CorrectUnary N C other) := by
  sorry

theorem recover_decomposition :
    ∃ recover : Finset L → TrinetTable V L → Decomposition V L,
      ∀ N T, Binary N → Recoverable N → 3 ≤ N.labels.card → InducedTable N T →
        Correct N (recover N.labels T) := by
  sorry


end TrinetDecompositionChallenge
