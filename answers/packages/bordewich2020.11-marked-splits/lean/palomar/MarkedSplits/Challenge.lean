module
public import Mathlib

@[expose] public noncomputable section
namespace MarkedSplits

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd


def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v


structure Coloured where
  G : Graph
  paths : Fin 4 → Finset Arc


def hidden (H : Coloured) : Finset V := by
  classical
  exact H.G.vertices.filter fun v =>
    (post H.G.arcs v).card = 2 ∧ ∀ i, (post (H.paths i) v).card < 2

def fullyVisited (H : Coloured) : Prop := ∀ v ∈ hidden H, ∀ i, (post (H.paths i) v).Nonempty

def WidthLE (H : Coloured) (w : ℕ) : Prop := ∀ i (S : Finset V), S ⊆ hidden H →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reaches (H.paths i) u v) → S.card ≤ w



/-- The old arc is subdivided once and a new pendant taxon is attached. -/
def insertMarker (G : Graph) (p c u z : V) : Graph :=
  ⟨insert u (insert z G.vertices),
    insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))), G.root⟩

theorem marker_size (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    (insertMarker G p c u z).vertices.card = G.vertices.card + 2 ∧
    (insertMarker G p c u z).arcs.card = G.arcs.card + 2 := by
  sorry

theorem marker_rank (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    rank (insertMarker G p c u z) = rank G := by
  sorry

/-- Inserting a pendant marker preserves acyclicity of the compact witness. -/
theorem marker_acyclic (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z)
    (h : V → ℕ) (htop : ∀ e ∈ G.arcs, h e.1 < h e.2) :
    ∃ h' : V → ℕ, ∀ e ∈ (insertMarker G p c u z).arcs, h' e.1 < h' e.2 := by
  sorry

/-- Subdivide a selected arc in a colour image. A colour that does not use the
old arc retains all its arcs. -/
def splitArc (A : Finset Arc) (p c u : V) : Finset Arc :=
  if (p,c) ∈ A then insert (p,u) (insert (u,c) (A.erase (p,c))) else A

theorem split_arc_preserves_path (A : Finset Arc) (p c u a b : V)
    (h : reaches A a b) : reaches (splitArc A p c u) a b := by
  sorry

def extendImage (A : Finset Arc) (p c u z : V) : Finset Arc :=
  insert (p,u) (insert (u,z) (splitArc A p c u))

theorem old_path_in_marked_image (A : Finset Arc) (p c u z a b : V)
    (h : reaches A a b) : reaches (extendImage A p c u z) a b := by
  sorry

theorem new_marker_reachable (A : Finset Arc) (p c u z a : V)
    (h : reaches A a p) : reaches (extendImage A p c u z) a z := by
  sorry

theorem colour_branches_at_marker (A : Finset Arc) (p c u z : V) (h : (p,c) ∈ A)
    (hcz : c ≠ z) : 2 ≤ (post (extendImage A p c u z) u).card := by
  sorry

theorem colour_branches_at_original_split (A : Finset Arc) (p c d u z : V)
    (old : (p,d) ∈ A) (hcd : d ≠ c) (hdu : d ≠ u) :
    2 ≤ (post (extendImage A p c u z) p).card := by
  sorry


open scoped BigOperators

private theorem predecessor_count (A : Finset Arc) (v : V) :
    (pre A v).card = (A.filter fun e => e.2 = v).card := by
  unfold pre
  apply Finset.card_image_of_injOn
  intro a ha b hb hf
  exact Prod.ext hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- The graph rank is the sum of indegree excesses at its nonroot vertices. -/
theorem rank_indegree_excess (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    rank G = ∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1) := by
  sorry

/-- Each multi-parent vertex pays for at least one unit of rank. -/
theorem reticulations_bounded_by_rank (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    (G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card).card ≤ rank G := by
  sorry

/-- A nontrivial contracted tree retains O(blocks + markers) edges.
All vertices outside the distinguished set have degree three. -/
theorem contracted_tree_edge_bound (distinguished other edges distinguishedDegree : ℕ)
    (tree : edges + 1 = distinguished + other)
    (degreeSum : 2*edges = distinguishedDegree + 3*other)
    (positiveDegree : distinguished ≤ distinguishedDegree) :
    edges + 3 ≤ 2*distinguished := by
  sorry

/-- Enumerating the cuts of the uncontracted edges has the claimed
single-exponential cost as a finite set cardinality. -/
theorem forest_cut_budget (edges : Finset Arc) (distinguished : ℕ)
    (cap : edges.card ≤ 2*distinguished) :
    edges.powerset.card ≤ 2 ^ (2*distinguished) := by
  sorry


/-- Predecessors are queried by their strict order in the remaining points. -/
def frontier (predecessor : V → V → Bool) (points : Finset V) : Finset V :=
  points.filter (fun v => ∀ u ∈ points, predecessor u v = false)

def extensions (predecessor : V → V → Bool) (w : ℕ) :
    ℕ → Finset V → Finset (List V)
  | 0, pts => if pts = ∅ then {[]} else ∅
  | fuel+1, pts =>
    if pts = ∅ then {[]}
    else
      let ready := frontier predecessor pts
      if ready.card ≤ w then
        ready.biUnion fun v =>
          (extensions predecessor w fuel (pts.erase v)).image (List.cons v)
      else ∅

/-- Each recursion has at most w children, and the empty order occurs once. -/
theorem width_enumeration_bound (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) : (extensions predecessor w fuel pts).card ≤ (max 1 w)^fuel := by
  sorry

/-- A complete order that chooses an available point at every step appears
in the finite family whenever the successive frontiers meet the width bound. -/
inductive AvailableOrder (predecessor : V → V → Bool) (w : ℕ) : Finset V → List V → Prop where
  | empty : AvailableOrder predecessor w ∅ []
  | next {pts : Finset V} {v : V} {tail : List V} :
      v ∈ frontier predecessor pts → (frontier predecessor pts).card ≤ w →
      AvailableOrder predecessor w (pts.erase v) tail →
      AvailableOrder predecessor w pts (v :: tail)

theorem available_order_enumerated (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) (order : List V) (h : AvailableOrder predecessor w pts order)
    (hlen : order.length ≤ fuel) : order ∈ extensions predecessor w fuel pts := by
  sorry

/-- The minimal remaining points form an antichain in each colour order. -/
theorem width_bounds_frontier (H : Coloured) (w : ℕ) (i : Fin 4) (pts : Finset V)
    (hs : pts ⊆ hidden H) (hw : WidthLE H w) :
    (frontier (fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)) pts).card ≤ w := by
  sorry

/-- A single-colour witness that uses both child arcs meets the definition
of a visible split. A shared hull edge gives such a witness. -/
theorem shared_arc_excludes_hidden (H : Coloured) (v a b : V) (i : Fin 4)
    (ha : ∀ j, (v,a) ∈ H.paths j) (hb : (v,b) ∈ H.paths i) (hab : a ≠ b) :
    v ∉ hidden H := by
  sorry

end MarkedSplits
