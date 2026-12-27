import Std

/-! The maps on the vertex and edge sets of a simple undirected graph are
recovered from an isomorphism of its two-leaf mixed network. The edges
are represented by their incidence relation, so neither endpoint is ordered. -/
namespace Semidirected

structure Bij (A B : Type) where
  toFun : A → B
  inv : B → A
  left : ∀ x, inv (toFun x) = x
  right : ∀ y, toFun (inv y) = y

instance {A B} : CoeFun (Bij A B) (fun _ => A → B) := ⟨Bij.toFun⟩

theorem Bij.injective {A B} (f : Bij A B) {x y} (h : f x = f y) : x = y :=
  (f.left x).symm.trans ((congrArg f.inv h).trans (f.left y))

def Bij.symm {A B} (f : Bij A B) : Bij B A := ⟨f.inv, f.toFun, f.right, f.left⟩

structure IncidenceIso {V E V' E' : Type} (g : V → E → Prop) (h : V' → E' → Prop) where
  vertex : Bij V V'
  edge : Bij E E'
  incident : ∀ v e, g v e ↔ h (vertex v) (edge e)

inductive Node (V E : Type) where
  | hub
  | spoke (v : V)
  | join (e : E)
  | fork (e : E)
  | terminal (b : Bool)
  | leaf (b : Bool)
  deriving DecidableEq

open Node
variable {V E V' E' : Type}

/-- Undirected adjacency in the encoded network. -/
def link : Node V E → Node V E → Prop
  | hub, spoke _ | spoke _, hub => True
  | join e, fork f | fork e, join f => e = f
  | terminal a, leaf b | leaf a, terminal b => a = b
  | _, _ => False

/-- Directed adjacency in the encoded network. Only reticulations receive arcs. -/
def arrow (g : V → E → Prop) : Node V E → Node V E → Prop
  | spoke v, join e => g v e
  | spoke _, terminal _ | fork _, terminal _ => True
  | _, _ => False

structure MixedIso (g : V → E → Prop) (h : V' → E' → Prop) where
  nodes : Bij (Node V E) (Node V' E')
  undirected : ∀ a b, link a b ↔ link (nodes a) (nodes b)
  directed : ∀ a b, arrow g a b ↔ arrow h (nodes a) (nodes b)
  labelled : ∀ b, nodes (leaf b) = leaf b

def MixedIso.symm {g : V → E → Prop} {h : V' → E' → Prop} (f : MixedIso g h) : MixedIso h g where
  nodes := f.nodes.symm
  undirected x y := by simpa [Bij.symm, f.nodes.right] using
                           (f.undirected (f.nodes.inv x) (f.nodes.inv y)).symm
  directed x y := by simpa [Bij.symm, f.nodes.right] using
                          (f.directed (f.nodes.inv x) (f.nodes.inv y)).symm
  labelled b := by change f.nodes.inv (leaf b) = leaf b
                   rw [← f.labelled b, f.nodes.left]

def mapNodes (v : V → V') (e : E → E') : Node V E → Node V' E'
  | hub => hub
  | spoke x => spoke (v x)
  | join a => join (e a)
  | fork a => fork (e a)
  | terminal b => terminal b
  | leaf b => leaf b

def lift {g : V → E → Prop} {h : V' → E' → Prop} (f : IncidenceIso g h) : MixedIso g h where
  nodes := ⟨mapNodes f.vertex f.edge, mapNodes f.vertex.inv f.edge.inv,
    fun x => by cases x <;> simp [mapNodes, f.vertex.left, f.edge.left],
    fun x => by cases x <;> simp [mapNodes, f.vertex.right, f.edge.right]⟩
  undirected x y := by
    cases x <;> cases y <;> simp [mapNodes, link]
    all_goals exact ⟨congrArg _, f.edge.injective⟩
  directed x y := by cases x <;> cases y <;> simp [mapNodes, arrow, f.incident]
  labelled _ := rfl

private theorem unique_hub {x y z : Node V E} (hy : link x y) (hz : link x z) (ne : y ≠ z) :
    x = hub := by
  cases x <;> cases y <;> cases z <;> simp_all [link]

theorem maps_hub {g : V → E → Prop} {h : V' → E' → Prop} (f : MixedIso g h)
    (two : ∃ u v : V, u ≠ v) : f.nodes hub = hub := by
  obtain ⟨u, v, huv⟩ := two
  apply unique_hub ((f.undirected hub (spoke u)).mp trivial)
    ((f.undirected hub (spoke v)).mp trivial)
  exact fun he => huv (Node.spoke.inj (f.nodes.injective he))

theorem maps_terminal {g : V → E → Prop} {h : V' → E' → Prop} (f : MixedIso g h)
    (b : Bool) : f.nodes (terminal b) = terminal b := by
  have edge := (f.undirected (leaf b) (terminal b)).mp (show b = b from rfl)
  rw [f.labelled b] at edge
  cases hh : f.nodes (terminal b) <;> simp_all [link]

theorem maps_spoke {g : V → E → Prop} {h : V' → E' → Prop} (f : MixedIso g h)
    (two : ∃ u v : V, u ≠ v) (v : V) : ∃ w, f.nodes (spoke v) = spoke w := by
  have edge := (f.undirected hub (spoke v)).mp trivial
  rw [maps_hub f two] at edge
  cases hh : f.nodes (spoke v) <;> simp_all [link]

theorem maps_join {g : V → E → Prop} {h : V' → E' → Prop} (f : MixedIso g h)
    (two : ∃ u v : V, u ≠ v) (nonempty : ∀ e, ∃ v, g v e) (e : E) :
    ∃ e', f.nodes (join e) = join e' := by
  obtain ⟨v, hv⟩ := nonempty e
  obtain ⟨w, hw⟩ := maps_spoke f two v
  have edge := (f.directed (spoke v) (join e)).mp hv
  rw [hw] at edge
  have nonterminal (b) : f.nodes (join e) ≠ terminal b := by
    rw [← maps_terminal f b]
    intro hy
    cases f.nodes.injective hy
  cases hh : f.nodes (join e) <;> simp_all [arrow]

variable {g : V → E → Prop} {h : V' → E' → Prop}

noncomputable def recover (f : MixedIso g h)
    (two : ∃ u v : V, u ≠ v) (two' : ∃ u v : V', u ≠ v)
    (full : ∀ e, ∃ v, g v e) (full' : ∀ e, ∃ v, h v e) : IncidenceIso g h := by
  let v := fun x => Classical.choose (maps_spoke f two x)
  let vi := fun x => Classical.choose (maps_spoke f.symm two' x)
  let e := fun x => Classical.choose (maps_join f two full x)
  let ei := fun x => Classical.choose (maps_join f.symm two' full' x)
  have vmap (x) : f.nodes (spoke x) = spoke (v x) := Classical.choose_spec (maps_spoke f two x)
  have vback (x) : f.nodes.inv (spoke x) = spoke (vi x) := Classical.choose_spec (maps_spoke f.symm two' x)
  have emap (x) : f.nodes (join x) = join (e x) := Classical.choose_spec (maps_join f two full x)
  have eback (x) : f.nodes.inv (join x) = join (ei x) := Classical.choose_spec (maps_join f.symm two' full' x)
  refine ⟨⟨v, vi, ?_, ?_⟩, ⟨e, ei, ?_, ?_⟩, ?_⟩
  · intro x
    apply Node.spoke.inj (E := E)
    rw [← vback, ← vmap, f.nodes.left]
  · intro x
    apply Node.spoke.inj (E := E')
    rw [← vmap, ← vback, f.nodes.right]
  · intro x
    apply Node.join.inj (V := V)
    rw [← eback, ← emap, f.nodes.left]
  · intro x
    apply Node.join.inj (V := V')
    rw [← emap, ← eback, f.nodes.right]
  · intro x y
    have iff := f.directed (spoke x) (join y)
    rw [vmap, emap] at iff
    exact iff

theorem iso_iff (two : ∃ u v : V, u ≠ v) (two' : ∃ u v : V', u ≠ v)
    (full : ∀ e, ∃ v, g v e) (full' : ∀ e, ∃ v, h v e) :
    Nonempty (MixedIso g h) ↔ Nonempty (IncidenceIso g h) :=
  ⟨fun ⟨f⟩ => ⟨recover f two two' full full'⟩, fun ⟨f⟩ => ⟨lift f⟩⟩

theorem lift_recovers_nodes (f : MixedIso g h)
    (two : ∃ u v : V, u ≠ v) (two' : ∃ u v : V', u ≠ v)
    (full : ∀ e, ∃ v, g v e) (full' : ∀ e, ∃ v, h v e) (x : Node V E) :
    (lift (recover f two two' full full')).nodes x = f.nodes x := by
  cases x with
  | hub => exact (maps_hub f two).symm
  | spoke v => exact (Classical.choose_spec (maps_spoke f two v)).symm
  | join e => exact (Classical.choose_spec (maps_join f two full e)).symm
  | fork e =>
    let e' := Classical.choose (maps_join f two full e)
    have edge := (f.undirected (join e) (fork e)).mp (show e = e from rfl)
    rw [Classical.choose_spec (maps_join f two full e)] at edge
    change fork e' = f.nodes (fork e)
    cases hh : f.nodes (fork e) <;> simp_all [link, e']
  | terminal b => exact (maps_terminal f b).symm
  | leaf b => exact (f.labelled b).symm

/-- A simple undirected graph represented by its vertices, edges and
incidence relation. Each edge is a unique unordered pair of endpoints. -/
structure Simple (g : V → E → Prop) : Prop where
  ends : ∀ e, ∃ x y, x ≠ y ∧ ∀ z, g z e ↔ z = x ∨ z = y
  ext : ∀ e d, (∀ x, g x e ↔ g x d) → e = d

def Adj (g : V → E → Prop) (x y : V) : Prop := x ≠ y ∧ ∃ e, g x e ∧ g y e

structure GraphIso (g : V → E → Prop) (h : V' → E' → Prop) where
  vertices : Bij V V'
  adj : ∀ x y, Adj g x y ↔ Adj h (vertices x) (vertices y)

theorem Simple.nonempty (s : Simple g) (e : E) : ∃ x, g x e := by
  obtain ⟨x, y, _, pairs⟩ := s.ends e
  exact ⟨x, (pairs x).mpr (Or.inl rfl)⟩

private theorem pair_spec (s : Simple g) (e : E) {x y : V} (hne : x ≠ y)
    (hx : g x e) (hy : g y e) (z : V) : g z e ↔ z = x ∨ z = y := by
  obtain ⟨a, b, _, pairs⟩ := s.ends e
  rcases (pairs x).mp hx with h | h <;> rcases (pairs y).mp hy with j | j
  · exact False.elim (hne (h.trans j.symm))
  · rw [h, j]; exact pairs z
  · rw [h, j, or_comm]; exact pairs z
  · exact False.elim (hne (h.trans j.symm))

def graphOfIncidence (f : IncidenceIso g h) : GraphIso g h where
  vertices := f.vertex
  adj x y := by
    constructor
    · rintro ⟨hne, e, hx, hy⟩
      exact ⟨fun eq => hne (f.vertex.injective eq), f.edge e,
        (f.incident x e).mp hx, (f.incident y e).mp hy⟩
    · rintro ⟨hne, e, hx, hy⟩
      refine ⟨fun eq => hne (congrArg _ eq), f.edge.inv e, ?_, ?_⟩
      · apply (f.incident _ _).mpr
        rwa [f.edge.right]
      · apply (f.incident _ _).mpr
        rwa [f.edge.right]

def GraphIso.symm (f : GraphIso g h) : GraphIso h g where
  vertices := f.vertices.symm
  adj x y := by simpa [Bij.symm, f.vertices.right] using
                     (f.adj (f.vertices.inv x) (f.vertices.inv y)).symm

theorem map_edge_exists (s : Simple g) (s' : Simple h) (f : GraphIso g h) (e : E) :
    ∃ d, ∀ x, g x e ↔ h (f.vertices x) d := by
  obtain ⟨u, v, ne, ends⟩ := s.ends e
  obtain ⟨ne', d, hu, hv⟩ := (f.adj u v).mp
    ⟨ne, e, (ends u).mpr (Or.inl rfl), (ends v).mpr (Or.inr rfl)⟩
  refine ⟨d, fun x => ?_⟩
  rw [ends, pair_spec s' d ne' hu hv]
  exact or_congr ⟨congrArg _, f.vertices.injective⟩ ⟨congrArg _, f.vertices.injective⟩

noncomputable def incidenceOfGraph (s : Simple g) (s' : Simple h) (f : GraphIso g h) :
    IncidenceIso g h := by
  let edge := fun e => Classical.choose (map_edge_exists s s' f e)
  let back := fun d => Classical.choose (map_edge_exists s' s f.symm d)
  have forward (e x) : g x e ↔ h (f.vertices x) (edge e) :=
    Classical.choose_spec (map_edge_exists s s' f e) x
  have reverse (d z) : h z d ↔ g (f.vertices.inv z) (back d) :=
    Classical.choose_spec (map_edge_exists s' s f.symm d) z
  refine ⟨f.vertices, ⟨edge, back, ?_, ?_⟩, fun x e => forward e x⟩
  · intro e
    apply s.ext
    intro x
    simpa only [f.vertices.left] using ((forward e x).trans (reverse (edge e) (f.vertices x))).symm
  · intro d
    apply s'.ext
    intro z
    simpa only [f.vertices.right] using ((reverse d z).trans (forward (back d) (f.vertices.inv z))).symm

/-- On simple graphs with at least two vertices on each side, an ordinary
adjacency-preserving vertex bijection exists exactly when the mixed
networks admit a leaf-fixing isomorphism. The paper uses three or more
vertices per input to satisfy the network's degree convention. -/
theorem graph_iso_iff_mixed (s : Simple g) (s' : Simple h)
    (two : ∃ u v : V, u ≠ v) (two' : ∃ u v : V', u ≠ v) :
    Nonempty (GraphIso g h) ↔ Nonempty (MixedIso g h) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨lift (incidenceOfGraph s s' f)⟩
  · rintro ⟨f⟩
    exact ⟨graphOfIncidence (recover f two two' s.nonempty s'.nonempty)⟩

/-- Agreement on the input vertices forces agreement on every internal
node. Simplicity is used to distinguish edges with the same endpoints. -/
theorem determined_by_spokes (s : Simple g) (s' : Simple h)
    (two : ∃ u v : V, u ≠ v) (two' : ∃ u v : V', u ≠ v)
    (f k : MixedIso g h) (agree : ∀ x, f.nodes (spoke x) = k.nodes (spoke x))
    (x : Node V E) : f.nodes x = k.nodes x := by
  let a := recover f two two' s.nonempty s'.nonempty
  let b := recover k two two' s.nonempty s'.nonempty
  have ha (x) : (lift a).nodes x = f.nodes x :=
    lift_recovers_nodes f two two' s.nonempty s'.nonempty x
  have hb (x) : (lift b).nodes x = k.nodes x :=
    lift_recovers_nodes k two two' s.nonempty s'.nonempty x
  have av (v) : a.vertex v = b.vertex v :=
    Node.spoke.inj ((ha (spoke v)).trans ((agree v).trans (hb (spoke v)).symm))
  have ae (e) : a.edge e = b.edge e := by
    apply s'.ext
    intro z
    let v := a.vertex.inv z
    have t : a.vertex v = z := a.vertex.right z
    have u : b.vertex v = z := (av v).symm.trans t
    have h1 := a.incident v e
    have h2 := b.incident v e
    rw [t] at h1
    rw [u] at h2
    exact h1.symm.trans h2
  rw [← ha, ← hb]
  cases x <;> simp [lift, mapNodes, av, ae]

/-- Insert a binary root in the star edge of a chosen spoke. This choice
is used for the rooting witness and is erased in the output. -/
def rooted (g : V → E → Prop) (pick : V) : Option (Node V E) → Option (Node V E) → Prop
  | none, some hub => True
  | none, some (spoke v) => v = pick
  | some hub, some (spoke v) => v ≠ pick
  | some (join e), some (fork f) => e = f
  | some (terminal a), some (leaf b) => a = b
  | some x, some y => arrow g x y
  | _, _ => False

def layer : Option (Node V E) → Nat
  | none => 0
  | some hub => 1
  | some (spoke _) => 2
  | some (join _) => 3
  | some (fork _) => 4
  | some (terminal _) => 5
  | some (leaf _) => 6

theorem rooted_increases (g : V → E → Prop) (pick : V)
    {x y} (edge : rooted g pick x y) : layer x < layer y := by
  cases x with
  | none =>
    cases y with
    | none => contradiction
    | some y => cases y <;> simp_all [rooted, layer, arrow]
  | some x =>
    cases y with
    | none => cases x <;> contradiction
    | some y => cases x <;> cases y <;> simp_all [rooted, layer, arrow]

def IsReticulation : Node V E → Prop
  | join _ | terminal _ => True
  | _ => False

private def ordinaryParent [DecidableEq V] (pick : V) : Node V E → Option (Node V E)
  | hub => none
  | spoke v => if v = pick then none else some hub
  | fork e => some (join e)
  | leaf b => some (terminal b)
  | _ => none

private theorem parent_forced [DecidableEq V] (g : V → E → Prop) (pick : V)
    {x y} (ordinary : ¬IsReticulation y) (edge : rooted g pick x (some y)) :
    x = ordinaryParent pick y := by
  cases x with
  | none => cases y <;> simp_all [ordinaryParent, rooted, IsReticulation]
  | some x => cases x <;> cases y <;> simp_all [ordinaryParent, rooted, arrow, IsReticulation]

theorem reticulation_iff_two_parents (s : Simple g) (two : ∃ u v : V, u ≠ v)
    (pick : V) (y : Node V E) :
    IsReticulation y ↔ ∃ x z, x ≠ z ∧ rooted g pick x (some y) ∧ rooted g pick z (some y) := by
  classical
  constructor
  · intro r
    cases y with
    | join e =>
      obtain ⟨u,v,ne,pair⟩ := s.ends e
      exact ⟨some (spoke u), some (spoke v), fun eq => ne (Node.spoke.inj (Option.some.inj eq)),
        (pair u).mpr (Or.inl rfl), (pair v).mpr (Or.inr rfl)⟩
    | terminal b =>
      obtain ⟨u,v,ne⟩ := two
      exact ⟨some (spoke u), some (spoke v), fun eq => ne (Node.spoke.inj (Option.some.inj eq)),
        trivial, trivial⟩
    | _ => contradiction
  · rintro ⟨x,z,ne,e1,e2⟩
    apply Classical.byContradiction
    intro hy
    exact ne ((parent_forced g pick hy e1).trans (parent_forced g pick hy e2).symm)

theorem keeps_reticulation_arcs (g : V → E → Prop) (pick : V) (x y : Node V E) :
    arrow g x y ↔ rooted g pick (some x) (some y) ∧ IsReticulation y := by
  cases x <;> cases y <;> simp [rooted, IsReticulation, arrow]

/-- The arcs into ordinary nodes are undirected and the two root children
are linked by suppressing the inserted degree-two root. -/
theorem recovers_undirected_edges (g : V → E → Prop) (pick : V) (x y : Node V E) :
    link x y ↔ (rooted g pick (some x) (some y) ∧ ¬IsReticulation y) ∨
      (rooted g pick (some y) (some x) ∧ ¬IsReticulation x) ∨
      (x ≠ y ∧ rooted g pick none (some x) ∧ rooted g pick none (some y)) := by
  classical
  cases x <;> cases y <;> simp [rooted, arrow, link, IsReticulation, eq_comm]
  all_goals first | exact (Classical.em _).symm | exact fun ne e f => ne (e.symm.trans f)

end Semidirected
