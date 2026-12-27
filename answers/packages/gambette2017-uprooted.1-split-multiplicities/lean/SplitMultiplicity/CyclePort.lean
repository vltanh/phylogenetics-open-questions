import SplitMultiplicity.BridgeCuts

/-!
# Redundant bridge cuts at an actual cycle port

The hypotheses describe endpoints, the complete incident-edge list at one
unlabelled degree-three vertex, and a walk between the two cycle neighbours
avoiding its three incident edges. No cut multiplicity, equality of leaf
shores, or assertion that the alternative pair is a bond is assumed.

Kernel-checked proof library; see docs/SCOPE.md for the formal boundaries.
-/

namespace SplitMultiplicity.BridgeCuts.EdgeGraph

universe u v w

variable {V : Type u} {E : Type v} {X : Type w}
variable [DecidableEq E]

/-- Endpoints of an undirected edge, without choosing its stored orientation. -/
def Joins (G : EdgeGraph V E) (e : E) (x y : V) : Prop :=
  (G.left e = x ∧ G.right e = y) ∨ (G.left e = y ∧ G.right e = x)

theorem joins_symm (G : EdgeGraph V E) {e : E} {x y : V}
    (h : G.Joins e x y) : G.Joins e y x := by
  exact Or.symm h

theorem reach_edge (G : EdgeGraph V E) (active : E → Prop) (e : E)
    (he : active e) : G.Reach active (G.left e) (G.right e) := by
  exact Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

theorem reach_of_joins (G : EdgeGraph V E) (active : E → Prop)
    {e : E} {x y : V} (h : G.Joins e x y) (he : active e) :
    G.Reach active x y := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa only [Reach, hl, hr] using G.reach_edge active e he
  · exact Relation.EqvGen.symm _ _
      (by simpa only [Reach, hl, hr] using G.reach_edge active e he)

/-- An undirected endpoint description may be used with any vertex map. -/
theorem mapped_endpoints_reach_of_joins (G : EdgeGraph V E)
    (active : E → Prop) (f : V → V) {e : E} {x y : V}
    (h : G.Joins e x y) (hxy : G.Reach active (f x) (f y)) :
    G.Reach active (f (G.left e)) (f (G.right e)) := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa only [Reach, hl, hr] using hxy
  · exact Relation.EqvGen.symm _ _ (by simpa only [Reach, hl, hr] using hxy)

/-- Map a literal walk by replacing every traversed edge by a literal walk. -/
theorem reach_map_vertices (G : EdgeGraph V E) (active active' : E → Prop)
    (f : V → V)
    (hedge : ∀ e, active e → G.Reach active' (f (G.left e)) (f (G.right e)))
    {x y : V} (hxy : G.Reach active x y) : G.Reach active' (f x) (f y) := by
  induction hxy with
  | rel x y h =>
      rcases h with ⟨e, he, rfl, rfl⟩
      exact hedge e he
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z h k ih ik => exact Relation.EqvGen.trans _ _ _ ih ik

/-- In a connected graph, bypasses for the deleted edges preserve connectivity. -/
theorem connectedAfter_of_edge_reachable (G : EdgeGraph V E) (F : Finset E)
    (hconnected : G.ConnectedAfter ∅)
    (hedge : ∀ e, G.ReachAfter F (G.left e) (G.right e)) :
    G.ConnectedAfter F := by
  intro x y
  exact G.reach_map_vertices (fun e => e ∉ (∅ : Finset E)) (fun e => e ∉ F)
    id (fun e _ => hedge e) (hconnected x y)

/-- The two endpoints of a bridge are separated when that bridge is deleted. -/
theorem bridge_endpoints_not_reachable (G : EdgeGraph V E) (e : E)
    (hconnected : G.ConnectedAfter ∅) (hbridge : G.IsCut {e}) :
    ¬ G.ReachAfter {e} (G.left e) (G.right e) := by
  intro he
  apply hbridge
  apply G.connectedAfter_of_edge_reachable {e} hconnected
  intro f
  by_cases hf : f = e
  · subst f
    exact he
  · exact G.reach_edge (fun f => f ∉ ({e} : Finset E)) f (by simpa using hf)

/-- Connectivity is preserved when fewer edges are deleted. -/
theorem connectedAfter_of_subset (G : EdgeGraph V E) {D F : Finset E}
    (hsub : D ⊆ F) (hF : G.ConnectedAfter F) : G.ConnectedAfter D := by
  intro x y
  exact G.reach_mono (fun e he hD => he (hsub hD)) (hF x y)

/-- The literal local data at a cycle vertex whose third incident edge is `e`.
The walk `around` is the rest of the cycle; its length is not prescribed, so
the theorem also applies to more general graphs having this local structure. -/
structure CyclePort (G : EdgeGraph V E) (port outer first second : V)
    (e a b : E) : Prop where
  outer_edge : G.Joins e port outer
  first_edge : G.Joins a port first
  second_edge : G.Joins b port second
  outer_ne : outer ≠ port
  first_ne : first ≠ port
  second_ne : second ≠ port
  outer_first : e ≠ a
  outer_second : e ≠ b
  first_second : a ≠ b
  incident : ∀ f, G.left f = port ∨ G.right f = port → f = e ∨ f = a ∨ f = b
  around : G.ReachAfter {e, a, b} first second

namespace CyclePort

variable {G : EdgeGraph V E} {port outer first second : V} {e a b : E}

private noncomputable def movePort (port target x : V) : V := by
  classical
  exact if x = port then target else x

@[simp] private theorem movePort_self (port target : V) :
    movePort port target port = target := by
  classical
  simp [movePort]

@[simp] private theorem movePort_of_ne (port target x : V) (hx : x ≠ port) :
    movePort port target x = x := by
  classical
  simp [movePort, hx]

private theorem other_edge_endpoints (h : G.CyclePort port outer first second e a b)
    {f : E} (he : f ≠ e) (ha : f ≠ a) (hb : f ≠ b) :
    G.left f ≠ port ∧ G.right f ≠ port := by
  constructor
  · intro hp
    rcases h.incident f (Or.inl hp) with hf | hf | hf
    · exact he hf
    · exact ha hf
    · exact hb hf
  · intro hp
    rcases h.incident f (Or.inr hp) with hf | hf | hf
    · exact he hf
    · exact ha hf
    · exact hb hf

private theorem around_without_pair (h : G.CyclePort port outer first second e a b) :
    G.ReachAfter {a, b} first second := by
  apply G.reach_mono ?_ h.around
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
  tauto

/-- Moving the unlabelled port into the cycle side transports every walk
that avoids the external bridge to a walk avoiding the two cycle edges. -/
theorem reach_delete_bridge_to_pair (h : G.CyclePort port outer first second e a b)
    {x y : V} (hxy : G.ReachAfter {e} x y) :
    G.ReachAfter {a, b} (movePort port first x) (movePort port first y) := by
  classical
  apply G.reach_map_vertices (fun f => f ∉ ({e} : Finset E))
    (fun f => f ∉ ({a, b} : Finset E)) (movePort port first) ?_ hxy
  intro f hf
  have hfe : f ≠ e := by simpa using hf
  by_cases hfa : f = a
  · subst f
    apply G.mapped_endpoints_reach_of_joins _ _ h.first_edge
    simpa only [ReachAfter, Reach, movePort_self, movePort_of_ne port first first h.first_ne] using
      (Relation.EqvGen.refl first : G.ReachAfter {a, b} first first)
  · by_cases hfb : f = b
    · subst f
      apply G.mapped_endpoints_reach_of_joins _ _ h.second_edge
      simpa only [ReachAfter, Reach, movePort_self, movePort_of_ne port first second h.second_ne] using
        h.around_without_pair
    · obtain ⟨hl, hr⟩ := h.other_edge_endpoints hfe hfa hfb
      have hactive : f ∉ ({a, b} : Finset E) := by simp [hfa, hfb]
      simpa only [movePort_of_ne port first (G.left f) hl,
        movePort_of_ne port first (G.right f) hr] using
        G.reach_edge (fun f => f ∉ ({a, b} : Finset E)) f hactive

/-- Moving the port into the external side transports every walk avoiding
the two cycle edges to a walk avoiding the external bridge. -/
theorem reach_delete_pair_to_bridge (h : G.CyclePort port outer first second e a b)
    {x y : V} (hxy : G.ReachAfter {a, b} x y) :
    G.ReachAfter {e} (movePort port outer x) (movePort port outer y) := by
  classical
  apply G.reach_map_vertices (fun f => f ∉ ({a, b} : Finset E))
    (fun f => f ∉ ({e} : Finset E)) (movePort port outer) ?_ hxy
  intro f hf
  have hfa : f ≠ a := by intro he; exact hf (by simp [he])
  have hfb : f ≠ b := by intro he; exact hf (by simp [he])
  by_cases hfe : f = e
  · subst f
    apply G.mapped_endpoints_reach_of_joins _ _ h.outer_edge
    simpa only [ReachAfter, Reach, movePort_self, movePort_of_ne port outer outer h.outer_ne] using
      (Relation.EqvGen.refl outer : G.ReachAfter {e} outer outer)
  · obtain ⟨hl, hr⟩ := h.other_edge_endpoints hfe hfa hfb
    simpa only [movePort_of_ne port outer (G.left f) hl,
      movePort_of_ne port outer (G.right f) hr] using
      G.reach_edge (fun f => f ∉ ({e} : Finset E)) f (by simpa using hfe)

/-- The two deletions induce exactly the same connectivity away from the port.
This conclusion is proved from actual endpoints and an actual cycle walk. -/
theorem reach_away_iff (h : G.CyclePort port outer first second e a b)
    {x y : V} (hx : x ≠ port) (hy : y ≠ port) :
    G.ReachAfter {e} x y ↔ G.ReachAfter {a, b} x y := by
  constructor
  · intro hxy
    simpa only [movePort_of_ne port first x hx, movePort_of_ne port first y hy] using
      h.reach_delete_bridge_to_pair hxy
  · intro hxy
    simpa only [movePort_of_ne port outer x hx, movePort_of_ne port outer y hy] using
      h.reach_delete_pair_to_bridge hxy

/-- Deleting the first cycle edge leaves the whole graph connected: the other
cycle edge and the rest-of-cycle walk explicitly bypass it. -/
theorem connectedAfter_first (h : G.CyclePort port outer first second e a b)
    (hconnected : G.ConnectedAfter ∅) : G.ConnectedAfter {a} := by
  apply G.connectedAfter_of_edge_reachable {a} hconnected
  intro f
  by_cases hf : f = a
  · subst f
    have hb : G.ReachAfter {a} port second :=
      G.reach_of_joins (fun f => f ∉ ({a} : Finset E)) h.second_edge
        (by simpa using h.first_second.symm)
    have haround : G.ReachAfter {a} first second := by
      apply G.reach_mono ?_ h.around_without_pair
      intro f hf hfa
      exact hf (by simp only [Finset.mem_singleton] at hfa; simp [hfa])
    have hpath : G.ReachAfter {a} port first :=
      Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ haround)
    exact G.mapped_endpoints_reach_of_joins (fun f => f ∉ ({a} : Finset E))
      id h.first_edge hpath
  · exact G.reach_edge (fun f => f ∉ ({a} : Finset E)) f (by simpa using hf)

/-- The same explicit bypass argument for the second cycle edge. -/
theorem connectedAfter_second (h : G.CyclePort port outer first second e a b)
    (hconnected : G.ConnectedAfter ∅) : G.ConnectedAfter {b} := by
  apply G.connectedAfter_of_edge_reachable {b} hconnected
  intro f
  by_cases hf : f = b
  · subst f
    have ha : G.ReachAfter {b} port first :=
      G.reach_of_joins (fun f => f ∉ ({b} : Finset E)) h.first_edge
        (by simpa using h.first_second)
    have haround : G.ReachAfter {b} first second := by
      apply G.reach_mono ?_ h.around_without_pair
      intro f hf hfb
      exact hf (by simp only [Finset.mem_singleton] at hfb; simp [hfb])
    have hpath : G.ReachAfter {b} port second :=
      Relation.EqvGen.trans _ _ _ ha haround
    exact G.mapped_endpoints_reach_of_joins (fun f => f ∉ ({b} : Finset E))
      id h.second_edge hpath
  · exact G.reach_edge (fun f => f ∉ ({b} : Finset E)) f (by simpa using hf)

/-- If the third edge is a bridge, the two cycle edges form a genuine bond. -/
theorem pair_isBond (h : G.CyclePort port outer first second e a b)
    (hconnected : G.ConnectedAfter ∅) (hbridge : G.IsCut {e}) :
    G.IsBond {a, b} := by
  have hnot : ¬ G.ReachAfter {e} port outer := by
    intro hpath
    apply G.bridge_endpoints_not_reachable e hconnected hbridge
    exact G.mapped_endpoints_reach_of_joins (fun f => f ∉ ({e} : Finset E))
      id h.outer_edge hpath
  have hfirst : G.ReachAfter {e} port first :=
    G.reach_of_joins (fun f => f ∉ ({e} : Finset E)) h.first_edge
      (by simpa using h.outer_first.symm)
  have hcut : G.IsCut {a, b} := by
    intro hc
    have hfo : G.ReachAfter {e} first outer :=
      (h.reach_away_iff h.first_ne h.outer_ne).mpr (hc first outer)
    exact hnot (Relation.EqvGen.trans _ _ _ hfirst hfo)
  refine ⟨hcut, ?_⟩
  intro D hD hcutD
  have haD : a ∈ D := by
    by_contra haD
    have hsub : D ⊆ ({b} : Finset E) := by
      intro f hf
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hD hf :
        f = a ∨ f = b) with hfa | hfb
      · subst f
        exact False.elim (haD hf)
      · exact Finset.mem_singleton.mpr hfb
    exact hcutD (G.connectedAfter_of_subset hsub (h.connectedAfter_second hconnected))
  have hbD : b ∈ D := by
    by_contra hbD
    have hsub : D ⊆ ({a} : Finset E) := by
      intro f hf
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hD hf :
        f = a ∨ f = b) with hfa | hfb
      · exact Finset.mem_singleton.mpr hfa
      · subst f
        exact False.elim (hbD hf)
    exact hcutD (G.connectedAfter_of_subset hsub (h.connectedAfter_first hconnected))
  exact Finset.insert_subset_iff.mpr ⟨haD, Finset.singleton_subset_iff.mpr hbD⟩

/-- Labels outside the port have the same shore for the bridge singleton and
the alternative cycle pair. The port itself is permitted to change sides. -/
theorem leafComponent_pair_eq (h : G.CyclePort port outer first second e a b)
    (leaf : X → V) (anchor : X) (hleaf : ∀ x, leaf x ≠ port) :
    G.leafComponent {a, b} leaf anchor = G.leafComponent {e} leaf anchor := by
  ext x
  exact (h.reach_away_iff (hleaf anchor) (hleaf x)).symm

/-- A cycle-incident bridge at an unlabelled degree-three port has at least
two actual minimal cuts with its leaf split. This discharges redundancy from
concrete local graph data, rather than assuming a split-count formula. -/
theorem multiplicity_ge_two [Fintype E]
    (h : G.CyclePort port outer first second e a b)
    (leaf : X → V) (anchor : X) (hleaf : ∀ x, leaf x ≠ port)
    (hconnected : G.ConnectedAfter ∅) (hbridge : G.IsCut {e}) :
    2 ≤ G.multiplicity leaf anchor (G.leafComponent {e} leaf anchor) := by
  classical
  have hne : ({e} : Finset E) ≠ {a, b} := by
    intro heq
    have he : e ∈ ({a, b} : Finset E) := by rw [← heq]; simp
    simpa [h.outer_first, h.outer_second] using he
  have htwo : ({({e} : Finset E), ({a, b} : Finset E)} : Finset (Finset E)).card = 2 := by
    simp [hne]
  have hsub : ({({e} : Finset E), ({a, b} : Finset E)} : Finset (Finset E)) ⊆
      G.cutsWithShore leaf anchor (G.leafComponent {e} leaf anchor) := by
    intro F hF
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hF :
      F = {e} ∨ F = {a, b}) with hF | hF
    · subst F
      exact (G.mem_cutsWithShore leaf anchor _ {e}).mpr
        ⟨G.singleton_isBond_of_bridge e hconnected hbridge, rfl⟩
    · subst F
      exact (G.mem_cutsWithShore leaf anchor _ {a, b}).mpr
        ⟨h.pair_isBond hconnected hbridge, h.leafComponent_pair_eq leaf anchor hleaf⟩
  change 2 ≤ (G.cutsWithShore leaf anchor (G.leafComponent {e} leaf anchor)).card
  rw [← htwo]
  exact Finset.card_le_card hsub

end CyclePort
end SplitMultiplicity.BridgeCuts.EdgeGraph
