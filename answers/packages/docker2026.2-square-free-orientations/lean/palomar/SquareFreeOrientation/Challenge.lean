import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SquareFreeOrientationChallenge

abbrev Edge := ℕ × ℕ

def unordered (u v : ℕ) : Edge := (min u v, max u v)

structure Graph where
  n : ℕ
  edges : Finset Edge

def Graph.adj (G : Graph) (u v : ℕ) : Prop := unordered u v ∈ G.edges

def Graph.valid (G : Graph) : Prop :=
  ∀ e ∈ G.edges, e.1 < e.2 ∧ e.2 < G.n

def Graph.neighbors (G : Graph) (v : ℕ) : Finset ℕ :=
  (Finset.range G.n).filter (fun u => unordered u v ∈ G.edges)

def Graph.cubic (G : Graph) : Prop :=
  G.valid ∧ ∀ v < G.n, (G.neighbors v).card = 3

def Graph.girthAtLeast (G : Graph) (bound : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k) (cycle : Fin k → ℕ),
    Function.Injective cycle → (∀ i, cycle i < G.n) →
    (∀ i : Fin k, G.adj (cycle i)
      (cycle ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
    bound ≤ k

abbrev Arcs := Finset Edge

def rev (A : Arcs) : Arcs := A.image Prod.swap

def orientation (G : Graph) (A : Arcs) : Prop :=
  G.valid ∧
  (∀ e ∈ A, G.adj e.1 e.2) ∧
  (∀ e ∈ G.edges, (e ∈ A ∧ e.swap ∉ A) ∨ (e.swap ∈ A ∧ e ∉ A))

def reachable (A : Arcs) (u v : ℕ) : Prop :=
  Relation.TransGen (fun x y => (x,y) ∈ A) u v

def acyclic (A : Arcs) : Prop := ∀ u, ¬ reachable A u u

def ntExcept (A : Arcs) (exempt : Finset Edge) : Prop :=
  ∀ e ∈ A, unordered e.1 e.2 ∉ exempt → ¬ reachable (A.erase e) e.1 e.2

def isSource (A : Arcs) (v : ℕ) : Prop := ∀ u, (u,v) ∉ A

def isSink (A : Arcs) (v : ℕ) : Prop := ∀ u, (v,u) ∉ A

def ntST (G : Graph) (s t : ℕ) (A : Arcs) : Prop :=
  s < G.n ∧ t < G.n ∧ s ≠ t ∧ orientation G A ∧
  acyclic A ∧ ntExcept A ∅ ∧
  (∀ v < G.n, isSource A v ↔ v = s) ∧
  (∀ v < G.n, isSink A v ↔ v = t)

/- The wire table indexes points 1,…,7 by 0,…,6, and the
   lines 123,145,167,246,257,347,356 by 7,…,13. -/
def wireArcs : List Edge :=
  [(7,1),(7,2),(1,10),(1,11),(2,12),(2,13),
   (10,3),(10,5),(11,4),(11,6),(12,3),(13,4),
   (5,13),(6,12),(3,8),(4,8),(5,9),(6,9),(8,0),(9,0)]

def wire : Graph := ⟨14, wireArcs.toFinset.image (fun e => unordered e.1 e.2)⟩
def entry : ℕ := 7
def exit : ℕ := 0

/-- The fork indexes v by 0 and a0,…,f0,a1,…,f1 by 1,…,12. -/
def forkArcs : List Edge :=
  [(2,1),(4,3),(6,5),(3,1),(5,3),(4,2),(6,4),(0,6),
   (8,7),(10,9),(12,11),(9,7),(11,9),(10,8),(12,10),(0,12),(8,2),(11,5)]

def fork : Graph := ⟨13, forkArcs.toFinset.image (fun e => unordered e.1 e.2)⟩
def ports : Finset ℕ := {0,1,7}
def stretched : Finset Edge := {(3,4),(9,10),(5,11)}

def forkCandidate (A : Arcs) (input : ℕ) : Prop :=
  input ∈ ports ∧ orientation fork A ∧ acyclic A ∧ ntExcept A stretched ∧
  (∀ v < fork.n, isSource A v ↔ v = input) ∧
  (∀ v < fork.n, isSink A v → v ∈ ports ∧ v ≠ input)

def Graph.newVertex (G : Graph) : Graph × ℕ :=
  (⟨G.n + 1, G.edges⟩, G.n)

def Graph.addWire (G : Graph) (u v : ℕ) : Graph :=
  let shifted := wire.edges.image (fun e => (G.n + e.1, G.n + e.2))
  ⟨G.n + wire.n, G.edges ∪ shifted ∪ {unordered u (G.n + entry), unordered (G.n + exit) v}⟩

def Graph.addFork (G : Graph) : Graph × (ℕ × ℕ × ℕ) :=
  let base := G.n
  let retained := (fork.edges \ stretched).image (fun e => (base + e.1, base + e.2))
  let withCore : Graph := ⟨base + fork.n, G.edges ∪ retained⟩
  let H := ((withCore.addWire (base + 3) (base + 4)).addWire (base + 9) (base + 10))
      .addWire (base + 5) (base + 11)
  (H, (base, base + 1, base + 7))

def extendFan (G : Graph) (outlets : List ℕ) : Graph × List ℕ :=
  match outlets with
  | [] => (G, [])
  | p :: rest =>
    let (H, v, a, b) := G.addFork
    (H.addWire p v, a :: b :: rest)

def makeFan (G : Graph) (outlets : List ℕ) (more : ℕ) : Graph × List ℕ :=
  (List.range more).foldl (fun state _ => extendFan state.1 state.2) (G, outlets)

abbrev Clause := ℕ × ℕ × ℕ

def Clause.list (c : Clause) : List ℕ := [c.1, c.2.1, c.2.2]

def ValidFormula (n : ℕ) (clauses : List Clause) : Prop :=
  3 ≤ n ∧
  (∀ c ∈ clauses, c.list.Nodup ∧ ∀ v ∈ c.list, v < n) ∧
  ∀ v < n, (clauses.filter (fun c => decide (v ∈ c.list))).length = 4

def NaeSat (clauses : List Clause) (value : ℕ → Bool) : Prop :=
  ∀ c ∈ clauses, (∃ x ∈ c.list, value x = true) ∧ (∃ y ∈ c.list, value y = false)

def addVariable (G : Graph) (source sink : ℕ) : Graph × List ℕ :=
  let (G1,p,p0,p1) := G.addFork
  let (G2,q,q0,q1) := G1.addFork
  let (G3,u) := G2.newVertex
  let skeleton := ((((G3.addWire source p).addWire q sink).addWire p0 u).addWire u q0).addWire p1 q1
  let (G4,central,a,b) := skeleton.addFork
  makeFan (G4.addWire u central) [a,b] 2

def addClause (state : Graph × (ℕ → List ℕ)) (c : Clause) :
    Graph × (ℕ → List ℕ) :=
  let (G,v) := state.1.newVertex
  c.list.foldl (fun (H, pending) i =>
    ((H.addWire (pending i).head! v), Function.update pending i (pending i).tail)) (G, state.2)

def reduce (n : ℕ) (clauses : List Clause) : Graph :=
  let (G1, sources) := makeFan ⟨2, ∅⟩ [0,0,0] (n-3)
  let (G2, sinks) := makeFan G1 [1,1,1] (n-3)
  let (G3, occurrences) := (List.range n).foldl (fun (G, pending) i =>
    let (H, available) := addVariable G sources[i]! sinks[i]!
    (H, Function.update pending i available)) (G2, fun _ => [])
  (clauses.foldl addClause (G3, occurrences)).1


/-- Explicit two-port graph and acyclic non-transitive orientation. -/
theorem wire_certificate :
    ntST wire entry exit wireArcs.toFinset ∧ wire.girthAtLeast 6 ∧
    (wire.neighbors entry).card = 2 ∧ (wire.neighbors exit).card = 2 ∧
    (∀ v < wire.n, v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3) := by
  sorry

/-- In any orientation of a graph with a substituted wire, the two attachments
    have compatible directions and there is a directed passage. -/
theorem wire_cut (G : Graph) (u v s t : ℕ) (hu : u < G.n) (hv : v < G.n)
    (hne : u ≠ v) (hs : s < G.n) (ht : t < G.n) (A : Arcs)
    (cert : ntST (G.addWire u v) s t A) :
    ((u, G.n + entry) ∈ A ∧ (G.n + exit, v) ∈ A ∧ reachable A u v) ∨
    ((v, G.n + exit) ∈ A ∧ (G.n + entry, u) ∈ A ∧ reachable A v u) := by
  sorry

/-- The finite fork check, after exempting the three replaced edges. -/
theorem fork_forces_central_input (A : Arcs) (p : ℕ)
    (candidate : forkCandidate A p) : p = 0 := by
  sorry

/-- All the core arcs of the successful orientation are safe. -/
theorem fork_witness :
    forkCandidate forkArcs.toFinset 0 ∧
    ntExcept forkArcs.toFinset ∅ ∧
    (∀ v < fork.n, isSink forkArcs.toFinset v ↔ v = 1 ∨ v = 7) := by
  sorry

/-- The concrete reduction produces cubic graphs with no cycle of length below six. -/
theorem reduction_cubic_girth (n : ℕ) (clauses : List Clause)
    (valid : ValidFormula n clauses) :
    (reduce n clauses).cubic ∧ (reduce n clauses).girthAtLeast 6 := by
  sorry

/-- Correctness in both directions for the designated source and sink. -/
theorem reduction_correct (n : ℕ) (clauses : List Clause)
    (valid : ValidFormula n clauses) :
    (∃ value, NaeSat clauses value) ↔
    (∃ A, ntST (reduce n clauses) 0 1 A) := by
  sorry

end SquareFreeOrientationChallenge
