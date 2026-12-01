import MinimumSpread.Runs

namespace MinimumSpread

variable {α ι : Type*} [DecidableEq α]

theorem arc_raises_level (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    level v = level u + 1 := by
  cases h <;> rfl

theorem walk_level (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : level v = level u + d := by
  induction h with
  | nil u => simp
  | cons ha hw ih =>
      have hlevel := arc_raises_level F ha
      omega

theorem walk_length_le_three (F : ι → Finset α) {u v : Vertex ι α} {d : ℕ}
    (h : Walk F u v d) : d ≤ 3 := by
  have hv : level v ≤ 3 := by cases v <;> simp [level]
  have heq := walk_level F h
  omega

theorem no_positive_closed_walk (F : ι → Finset α) {u : Vertex ι α} {d : ℕ}
    (h : Walk F u u d) : d = 0 := by
  have heq := walk_level F h
  omega

theorem temporal_arc (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    (Hybrid v → time u = time v) ∧ (¬ Hybrid v → time u < time v) := by
  cases h <;> simp [Hybrid, time]

theorem stack_free (F : ι → Finset α) {u v : Vertex ι α} (h : Arc F u v) :
    ¬ (Hybrid u ∧ Hybrid v) := by
  cases h <;> simp [Hybrid]

theorem leaf_terminal (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    ¬ Arc F (.leaf a) v := by
  intro h
  cases h

theorem gate_child_iff (F : ι → Finset α) (a : α) (v : Vertex ι α) :
    Arc F (.gate a) v ↔ v = .leaf a := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst v
    exact Arc.gateLeaf a

theorem row_parent_iff (F : ι → Finset α) (i : ι) (b : Bool) (u : Vertex ι α) :
    Arc F u (.row i b) ↔ u = .root := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst u
    exact Arc.rootRow i b

theorem leaf_parent_iff (F : ι → Finset α) (a : α) (u : Vertex ι α) :
    Arc F u (.leaf a) ↔ u = .gate a := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst u
    exact Arc.gateLeaf a

theorem row_two_children (F : ι → Finset α) (i : ι) (b : Bool)
    (hi : 2 ≤ (F i).card) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F (.row i b) u ∧ Arc F (.row i b) v := by
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (show 1 < (F i).card by omega)
  refine ⟨.gate a, .gate c, ?_, Arc.rowGate i b a ha, Arc.rowGate i b c hc⟩
  intro h
  exact hac (Vertex.gate.inj h)

theorem gate_two_parents (F : ι → Finset α) (a : α)
    (cover : ∀ x, ∃ i, x ∈ F i) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F u (.gate a) ∧ Arc F v (.gate a) := by
  obtain ⟨i, hi⟩ := cover a
  refine ⟨.row i false, .row i true, ?_,
    Arc.rowGate i false a hi, Arc.rowGate i true a hi⟩
  simp

theorem root_two_children (F : ι → Finset α) (i : ι) :
    ∃ u v : Vertex ι α, u ≠ v ∧ Arc F .root u ∧ Arc F .root v := by
  refine ⟨.row i false, .row i true, ?_, Arc.rootRow i false, Arc.rootRow i true⟩
  simp

theorem root_has_no_parent (F : ι → Finset α) (u : Vertex ι α) :
    ¬ Arc F u .root := by
  intro h
  cases h

theorem root_reaches (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) : ∃ d, Walk F .root u d := by
  cases u with
  | root => exact ⟨0, Walk.nil .root⟩
  | row i b => exact ⟨1, Walk.cons (Arc.rootRow i b) (Walk.nil _)⟩
  | gate a =>
      obtain ⟨i, hi⟩ := cover a
      exact ⟨2, Walk.cons (Arc.rootRow i false)
        (Walk.cons (Arc.rowGate i false a hi) (Walk.nil _))⟩
  | leaf a =>
      obtain ⟨i, hi⟩ := cover a
      exact ⟨3, Walk.cons (Arc.rootRow i false)
        (Walk.cons (Arc.rowGate i false a hi)
          (Walk.cons (Arc.gateLeaf a) (Walk.nil _)))⟩

theorem toLeaf_sound (F : ι → Finset α) {u : Vertex ι α} {a : α}
    (h : ToLeaf F u a) : clusterSpec F u a := by
  induction h with
  | here a => rfl
  | step ha hp ih =>
      cases ha with
      | rootRow i b => trivial
      | rowGate i b x hx =>
          change x = _ at ih
          subst x
          exact hx
      | gateLeaf x => exact ih

theorem toLeaf_iff (F : ι → Finset α) (cover : ∀ x, ∃ i, x ∈ F i)
    (u : Vertex ι α) (a : α) : ToLeaf F u a ↔ clusterSpec F u a := by
  constructor
  · exact toLeaf_sound F
  · intro h
    cases u with
    | root =>
        obtain ⟨i, hi⟩ := cover a
        exact ToLeaf.step (Arc.rootRow i false)
          (ToLeaf.step (Arc.rowGate i false a hi)
            (ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a)))
    | row i b =>
        exact ToLeaf.step (Arc.rowGate i b a h)
          (ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a))
    | gate x =>
        change x = a at h
        subst x
        exact ToLeaf.step (Arc.gateLeaf a) (ToLeaf.here a)
    | leaf x =>
        change x = a at h
        subst x
        exact ToLeaf.here a

theorem descendants_eq [Fintype α] (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i) (u : Vertex ι α) :
    descendants F u = match u with
      | .root => Finset.univ
      | .row i _ => F i
      | .gate a => {a}
      | .leaf a => {a} := by
  classical
  cases u <;> ext a <;> simp [descendants, toLeaf_iff F cover, clusterSpec, eq_comm]

end MinimumSpread
