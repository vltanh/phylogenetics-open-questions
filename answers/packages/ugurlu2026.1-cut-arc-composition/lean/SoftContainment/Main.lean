module

public import SoftContainment.Model

@[expose] public section

namespace SoftContainment

private theorem reverse_path {V : Type*} {r : V → V → Prop}
    (symm : ∀ {u v}, r u v → r v u) {a b : V}
    (path : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.head (symm edge)

/-- An undirected bridge entering a vertex rules out a second parent there. -/
theorem cut_arc_head_unique {V : Type*} (n : Network V)
    (hReach : n.rootReachable) (hDag : n.acyclic) {u v : V}
    (hCut : n.cutArc u v) :
    ∀ a, n.arc a v → a = u := by
  have huv : u ≠ v := by
    intro he
    subst v
    exact hDag u (.single hCut.1)
  have noReverse : ¬ n.arc v u := fun edge => hDag u (.tail (.single hCut.1) edge)
  have split {w : V} (path : n.reaches n.root w) :
      n.reaches v w ∨ Relation.ReflTransGen (n.avoidsEdge u v) n.root w := by
    induction path with
    | refl => exact Or.inr .refl
    | @tail a b _ edge ih =>
      obtain hv | avoids := ih
      · exact Or.inl (hv.tail edge)
      by_cases h : a = u ∧ b = v
      · exact Or.inl (h.2 ▸ Relation.ReflTransGen.refl)
      · refine Or.inr (avoids.tail ⟨Or.inl edge, ?_⟩)
        rintro (hu | ⟨rfl, rfl⟩)
        · exact h hu
        · exact noReverse edge
  have pathU : Relation.ReflTransGen (n.avoidsEdge u v) n.root u := by
    obtain h | h := split (hReach u)
    · exact (hDag v (Relation.TransGen.tail' h hCut.1)).elim
    · exact h
  intro a ha
  by_contra hne
  have pathA : Relation.ReflTransGen (n.avoidsEdge u v) n.root a := by
    obtain h | h := split (hReach a)
    · exact (hDag v (Relation.TransGen.tail' h ha)).elim
    · exact h
  have pathReverse : Relation.ReflTransGen (n.avoidsEdge u v) u n.root := by
    apply reverse_path _ pathU
    intro _ _ edge
    refine ⟨edge.1.symm, ?_⟩
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact edge.2 (Or.inr ⟨h₂, h₁⟩)
    · exact edge.2 (Or.inl ⟨h₂, h₁⟩)
  exact hCut.2 ((pathReverse.trans pathA).tail
    ⟨Or.inl ha, fun h => h.elim (fun e => hne e.1) (fun e => huv e.2.symm)⟩)

/-- Every switching keeps a cut arc. -/
theorem cut_arc_is_selected {V : Type*} (n : Network V)
    (hReach : n.rootReachable) (hDag : n.acyclic) {u v : V}
    (hCut : n.cutArc u v) (f : V → V) :
    n.selected f u v := by
  refine ⟨hCut.1, ?_⟩
  rintro ⟨a, b, hne, ha, hb⟩
  exact (hne ((cut_arc_head_unique n hReach hDag hCut a ha).trans
    (cut_arc_head_unique n hReach hDag hCut b hb).symm)).elim

private theorem ancestors_comparable {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {a b z : Junction P X} (ha : s.reaches a z)
    (hb : s.reaches b z) : s.reaches a b ∨ s.reaches b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail y z hay hyz ih =>
    obtain h | ⟨w, hbw, hwz⟩ := Relation.ReflTransGen.cases_tail hb
    · subst b
      exact Or.inl (hay.tail hyz)
    · have he := tree.2.2.1 y w z hyz hwz
      subst w
      exact ih hbw

/-- Distinct outgoing ports of a piece have disjoint descendant label sets. -/
theorem distinct_ports_disjoint {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p : P} {a b : Junction P X} (ha : a ∈ s.ports p)
    (hb : b ∈ s.ports p) (hne : a ≠ b) : Disjoint (s.zone a) (s.zone b) := by
  have imposs {i j : Junction P X} (hi : i ∈ s.ports p) (hj : j ∈ s.ports p)
      (hij : i ≠ j) (r : s.reaches i j) : False := by
    obtain eq | ⟨w, hiw, hwj⟩ := Relation.ReflTransGen.cases_tail r
    · exact hij eq.symm
    · have he := tree.2.2.1 w (.inl p) j hwj hj
      subst w
      exact tree.2.1 (.inl p) (Relation.TransGen.head' hi hiw)
  rw [Set.disjoint_left]
  intro x xa xb
  exact (ancestors_comparable s tree xa xb).elim (imposs ha hb hne) (imposs hb ha hne.symm)

/-- A cluster meeting distinct ports has a unique projection piece. -/
theorem unique_projection_location {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p q : P} {c : Set X}
    (hp : s.atPiece p c) (hq : s.atPiece q c) : p = q := by
  have nested {i j : P} (hi : s.atPiece i c) (hj : s.atPiece j c)
      (h : s.reaches (.inl i) (.inl j)) : i = j := by
    obtain eq | ⟨w, hw, hdown⟩ := Relation.ReflTransGen.cases_head h
    · exact Sum.inl.inj eq
    have cover : c ⊆ s.zone w := fun x hx => hdown.trans (hj.1 hx)
    have one {v} (hv : v ∈ s.projection i c) : v = w := by
      by_contra hne
      obtain ⟨x, hxv, hxc⟩ := Set.not_disjoint_iff.mp hv.2
      exact Set.disjoint_left.mp (distinct_ports_disjoint s tree hv.1 hw hne)
        hxv (cover hxc)
    obtain ⟨a, ha, b, hb, hne⟩ := hi.2
    exact (hne ((one ha).trans (one hb).symm)).elim
  obtain ⟨a, ha, _⟩ := hp.2
  obtain ⟨x, _, hc⟩ := Set.not_disjoint_iff.mp ha.2
  exact (ancestors_comparable s tree (hp.1 hc) (hq.1 hc)).elim
    (nested hp hq) (fun h => (nested hq hp h).symm)

/-- Expanding a set of local ports and projecting it back recovers the same ports. -/
theorem expansion_projects {P X : Type*} (s : Skeleton P X) (tree : s.isTree)
    (p : P) (a : Set (Junction P X)) (ports : a ⊆ s.ports p) :
    s.projection p (s.expansion a) = a := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hvx, w, hw, hxw⟩ := Set.not_disjoint_iff.mp hv.2
    by_contra hne
    exact Set.disjoint_left.mp
      (distinct_ports_disjoint s tree hv.1 (ports hw) (fun eq => hne (eq ▸ hw))) hvx hxw
  · intro hv
    obtain ⟨x, hx⟩ := tree.2.2.2.2 v
    exact ⟨ports hv, Set.not_disjoint_iff.mpr ⟨x, hx, v, hv, hx⟩⟩

/-- A projected cluster expands to itself when it contains every port it meets. -/
theorem projection_expands {P X : Type*} (s : Skeleton P X)
    (p : P) (c : Set X) (within : c ⊆ s.zone (.inl p))
    (full : ∀ v ∈ s.projection p c, s.zone v ⊆ c) :
    s.expansion (s.projection p c) = c := by
  apply Set.Subset.antisymm
  · rintro x ⟨v, hv, hx⟩
    exact full v hv hx
  · intro x hx
    obtain impossible | ⟨v, hv, hvx⟩ := Relation.ReflTransGen.cases_head (within hx)
    · cases impossible
    · exact ⟨v, ⟨hv, Set.not_disjoint_iff.mpr ⟨x, hvx, hx⟩⟩, hvx⟩

private theorem zone_subset {P X : Type*} (s : Skeleton P X) {a b : Junction P X}
    (h : s.reaches a b) : s.zone b ⊆ s.zone a := fun _ hx => h.trans hx

private theorem expansion_within {P X : Type*} (s : Skeleton P X) {p : P}
    {a : Set (Junction P X)} (h : a ⊆ s.ports p) : s.expansion a ⊆ s.zone (.inl p) := by
  rintro x ⟨v, hv, hx⟩
  exact hx.head (h hv)

private theorem expansion_zone_laminar {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p : P} {a : Set (Junction P X)} (h : a ⊆ s.ports p)
    (j : Junction P X) :
    Disjoint (s.zone j) (s.expansion a) ∨
      s.zone j ⊆ s.expansion a ∨ s.expansion a ⊆ s.zone j := by
  by_cases hd : Disjoint (s.zone j) (s.expansion a)
  · exact Or.inl hd
  obtain ⟨x, hxj, w, hw, hxw⟩ := Set.not_disjoint_iff.mp hd
  have hxp : x ∈ s.zone (.inl p) := hxw.head (h hw)
  have comp := ancestors_comparable s tree hxj hxp
  refine Or.inr ?_
  rcases comp with jp | pj
  · exact Or.inr ((expansion_within s h).trans (zone_subset s jp))
  · obtain eq | ⟨v, hv, hvj⟩ := Relation.ReflTransGen.cases_head pj
    · exact Or.inr (eq ▸ expansion_within s h)
    have heq : v = w := by
      by_contra hne
      exact Set.disjoint_left.mp (distinct_ports_disjoint s tree hv (h hw) hne)
        (hvj.trans hxj) hxw
    subst v
    exact Or.inl fun x hx => ⟨w, hw, hvj.trans hx⟩

private theorem at_piece_not_single_port {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p : P} {c : Set X} (place : s.atPiece p c)
    {a : Junction P X} (ha : a ∈ s.ports p) : ¬ c ⊆ s.zone a := by
  obtain ⟨b, hb, d, hd, hne⟩ := place.2
  intro cover
  have allSame {v} (hv : v ∈ s.projection p c) : v = a := by
    by_contra hne'
    obtain ⟨x, hxv, hxc⟩ := Set.not_disjoint_iff.mp hv.2
    exact Set.disjoint_left.mp (distinct_ports_disjoint s tree hv.1 ha hne')
      hxv (cover hxc)
  exact hne ((allSame hb).trans (allSame hd).symm)

/-- No grafted cluster can partially overlap a port at its projection piece. -/
theorem crossing_precludes_membership {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (family : P → LocalClusters P X)
    (localFamily : ∀ p, s.localFamily p (family p)) {c : Set X}
    (crosses : s.rejected c) :
    c ∉ s.graftedClusters family := by
  obtain ⟨p, place, a, ha, notFull⟩ := crosses
  have outside := at_piece_not_single_port s tree place ha.1
  intro membership
  obtain ⟨j, rfl⟩ | ⟨q, ports, hports, rfl⟩ := membership
  · obtain ⟨x, hxa, hxj⟩ := Set.not_disjoint_iff.mp ha.2
    exact (ancestors_comparable s tree hxa hxj).elim
      (fun reach => outside (zone_subset s reach))
      (fun reach => notFull (zone_subset s reach))
  · rcases expansion_zone_laminar s tree ((localFamily q).2.2.1 ports hports).2 a with
      h | h | h
    · exact ha.2 h
    · exact notFull h
    · exact outside h

private theorem at_piece_nonempty {P X : Type*} (s : Skeleton P X)
    {p : P} {c : Set X} (place : s.atPiece p c) : c.Nonempty := by
  obtain ⟨a, ha, _⟩ := place.2
  obtain ⟨x, _, hx⟩ := Set.not_disjoint_iff.mp ha.2
  exact ⟨x, hx⟩

/-- A proper cluster meeting several ports is realized by its local projection. -/
theorem proper_cluster_projection {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (family : P → LocalClusters P X)
    (localFamily : ∀ p, s.localFamily p (family p)) {p : P} {c : Set X}
    (place : s.atPiece p c) (proper : c ≠ s.zone (.inl p))
    (expanded : s.expansion (s.projection p c) = c) :
    c ∈ s.graftedClusters family ↔ s.projection p c ∈ family p := by
  constructor
  · intro membership
    obtain ⟨x, hx⟩ := at_piece_nonempty s place
    rcases membership with ⟨j, hzone⟩ | ⟨q, a, ha, hexpand⟩
    · have hz : x ∈ s.zone j := hzone ▸ hx
      rcases ancestors_comparable s tree hz (place.1 hx) with jp | pj
      · exact (proper (Set.Subset.antisymm place.1 (hzone.symm ▸ zone_subset s jp))).elim
      · obtain eq | ⟨v, hv, hvj⟩ := Relation.ReflTransGen.cases_head pj
        · exact (proper (eq ▸ hzone)).elim
        · exact (at_piece_not_single_port s tree place hv (hzone.symm ▸ zone_subset s hvj)).elim
    · have ports := ((localFamily q).2.2.1 a ha).2
      have hz : x ∈ s.zone (.inl q) := expansion_within s ports (hexpand ▸ hx)
      have he : p = q := by
        rcases ancestors_comparable s tree (place.1 hx) hz with pq | qp
        · obtain eq | ⟨v, hv, hvq⟩ := Relation.ReflTransGen.cases_head pq
          · exact Sum.inl.inj eq
          · have hc : c ⊆ s.zone (.inl q) := hexpand.symm ▸ expansion_within s ports
            exact (at_piece_not_single_port s tree place hv (hc.trans (zone_subset s hvq))).elim
        · obtain eq | ⟨v, hv, hvp⟩ := Relation.ReflTransGen.cases_head qp
          · exact Sum.inl.inj eq.symm
          · obtain ⟨w, hw, hxw⟩ : x ∈ s.expansion a := hexpand ▸ hx
            have hsame : v = w := by
              by_contra hne
              exact Set.disjoint_left.mp (distinct_ports_disjoint s tree hv (ports hw) hne)
                (hvp.trans (place.1 hx)) hxw
            have all : s.zone (.inl p) ⊆ c := by
              intro y hy
              exact hexpand.symm ▸ (show y ∈ s.expansion a from ⟨w, hw, hsame ▸ hvp.trans hy⟩)
            exact (proper (Set.Subset.antisymm place.1 all)).elim
      subst q
      rw [hexpand, expansion_projects s tree p a ports]
      exact ha
  · intro h
    exact Or.inr ⟨p, s.projection p c, h, expanded.symm⟩

private theorem at_piece_or_zone {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {c : Set X} (hn : c.Nonempty) :
    (∃ j, c = s.zone j) ∨ ∃ p, s.atPiece p c := by
  obtain ⟨x, hx⟩ := hn
  have locate {u : Junction P X} (path : s.reaches u (.inr x)) :
      c ⊆ s.zone u → (∃ j, c = s.zone j) ∨ ∃ p, s.atPiece p c := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro cover
      refine Or.inl ⟨.inr x, Set.Subset.antisymm cover ?_⟩
      intro y hy
      obtain eq | ⟨v, edge, _⟩ := Relation.ReflTransGen.cases_head hy
      · exact (Sum.inr.inj eq) ▸ hx
      · exact (tree.2.2.2.1 x v edge).elim
    | @head a b edge down ih =>
      intro cover
      cases a with
      | inr z => exact (tree.2.2.2.1 z b edge).elim
      | inl p =>
        by_cases h : c ⊆ s.zone b
        · exact ih h
        · obtain ⟨y, hy, hnz⟩ := Set.not_subset.mp h
          obtain impossible | ⟨v, hv, hvy⟩ := Relation.ReflTransGen.cases_head (cover hy)
          · cases impossible
          · refine Or.inr ⟨p, cover, b, ⟨edge, Set.not_disjoint_iff.mpr ⟨x, down, hx⟩⟩,
                v, ⟨hv, Set.not_disjoint_iff.mpr ⟨y, hvy, hy⟩⟩, ?_⟩
            rintro rfl
            exact hnz hvy
  exact locate (tree.1 (.inr x)) fun y _ => tree.1 (.inr y)

/-- Global feasibility is equivalent to successful routing and independent local choices. -/
theorem cut_arc_reduction {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (options : P → Set (LocalClusters P X))
    (localFamily : ∀ p family, family ∈ options p → s.localFamily p family)
    (target : Set (Set X)) (nonempty : ∀ c ∈ target, c.Nonempty) :
    (∃ family : P → LocalClusters P X,
        (∀ p, family p ∈ options p) ∧ target ⊆ s.graftedClusters family) ↔
      (∀ c ∈ target, ¬ s.rejected c) ∧
      (∀ p, ∃ family ∈ options p, s.requirements target p ⊆ family) := by
  have expansion {p : P} {c : Set X} (place : s.atPiece p c) (valid : ¬ s.rejected c) :=
    projection_expands s p c place.1 fun v hv =>
      Classical.not_not.mp fun h => valid ⟨p, place, v, hv, h⟩
  constructor
  · rintro ⟨family, choices, realizes⟩
    have localRules p := localFamily p (family p) (choices p)
    have noReject c (hc : c ∈ target) : ¬ s.rejected c :=
      fun rejected => crossing_precludes_membership s tree family localRules rejected (realizes hc)
    refine ⟨noReject, fun p => ⟨family p, choices p, ?_⟩⟩
    rintro _ ⟨c, hc, place, proper, rfl⟩
    exact (proper_cluster_projection s tree family localRules place proper
      (expansion place (noReject c hc))).mp (realizes hc)
  · rintro ⟨noReject, localChoices⟩
    choose family choices realizes using localChoices
    refine ⟨family, choices, ?_⟩
    intro c hc
    rcases at_piece_or_zone s tree (nonempty c hc) with ⟨j, he⟩ | ⟨p, place⟩
    · exact Or.inl ⟨j, he⟩
    by_cases eq : c = s.zone (.inl p)
    · exact Or.inl ⟨.inl p, eq⟩
    · let project := s.projection p c
      have hreq : project ∈ s.requirements target p := ⟨c, hc, place, eq, rfl⟩
      exact Or.inr ⟨p, project, realizes p hreq, (expansion place (noReject c hc)).symm⟩

end SoftContainment
