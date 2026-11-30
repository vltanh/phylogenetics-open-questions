import GhostTransfer.Construction

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

private theorem fibre_one {A B : Type} [Fintype A] (f : A → B) (a : A) (b : B)
    (h : ∀ x, f x = b ↔ x = a) : Fintype.card {x : A // f x = b} = 1 := by
  classical
  letI : Unique {x : A // f x = b} :=
    { default := ⟨a, (h a).mpr rfl⟩
      uniq := by
        intro x
        apply Subtype.ext
        exact (h x.val).mp x.property }
  exact Fintype.card_unique

private theorem fibre_zero {A B : Type} [Fintype A] (f : A → B) (b : B)
    (h : ∀ x, f x ≠ b) : Fintype.card {x : A // f x = b} = 0 := by
  classical
  letI : IsEmpty {x : A // f x = b} := ⟨fun x => h x.val x.property⟩
  exact Fintype.card_eq_zero

theorem indegree_plant : I.indegree .plant = 0 := by
  apply fibre_zero
  intro a
  cases a <;> simp [head]

theorem outdegree_plant : I.outdegree .plant = 1 := by
  apply fibre_one I.tail .stem
  intro a
  cases a <;> simp [tail]

theorem indegree_crown : I.indegree .crown = 1 := by
  apply fibre_one I.head .stem
  intro a
  cases a <;> simp [head]

theorem indegree_inner (v : I.Inner) : I.indegree (.inner v) = 1 := by
  apply fibre_one I.head (.original v.val)
  intro a
  cases a <;> simp [head]

theorem outdegree_tip (s : S) : I.outdegree (.tip s) = 0 := by
  apply fibre_zero
  intro a
  cases a <;> simp [tail]

theorem outdegree_joint (s : I.Repeated) : I.outdegree (.joint s) = 1 := by
  apply fibre_one I.tail (.terminal s)
  intro a
  cases a <;> simp [tail]

def incomingTargetEquiv (s : S) : I.Copies s ≃ {a : Arc I // I.head a = I.leafTarget s} :=
  Equiv.ofBijective
    (fun o => ⟨I.occurrenceArc o.val, by rw [I.occurrence_head, o.property]⟩)
    (by
      constructor
      · intro o p h
        apply Subtype.ext
        exact I.occurrenceArc_injective (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        cases a with
        | stem => exact False.elim (I.leafTarget_ne_crown s ha.symm)
        | original v =>
          by_cases hv : I.event v = .leaf
          · have hl : I.species v = s := I.leafTarget_injective (by simpa [head, target, hv] using ha)
            exact ⟨⟨.inl ⟨v, hv⟩, hl⟩, rfl⟩
          · have hh : I.leafTarget s = .inner ⟨v, hv⟩ := by simpa [head, target, hv] using ha.symm
            exact False.elim (I.leafTarget_ne_inner s ⟨v, hv⟩ hh)
        | ghost t =>
          have hl : I.species (I.ghostLeaf t) = s := I.leafTarget_injective ha
          exact ⟨⟨.inr t, hl⟩, rfl⟩
        | terminal t =>
          unfold head leafTarget at ha
          split at ha
          · contradiction
          · rename_i hs
            have ht : t.val = s := Node.tip.inj ha
            exact False.elim (hs (ht ▸ t.property)))

theorem indegree_target (s : S) : I.indegree (I.leafTarget s) = I.multiplicity s := by
  rw [indegree, ← Fintype.card_congr (I.incomingTargetEquiv s), I.copies_card]

theorem indegree_joint (s : I.Repeated) : I.indegree (.joint s) = I.multiplicity s.val := by
  simpa [leafTarget, s.property] using I.indegree_target s.val

theorem indegree_tip_repeated (s : I.Repeated) : I.indegree (.tip s.val) = 1 := by
  apply fibre_one I.head (.terminal s)
  intro a
  cases a with
  | stem => simp [head]
  | terminal t => simp [head, Subtype.ext_iff]
  | ghost t =>
    simp only [head, reduceCtorEq, iff_false]
    unfold leafTarget
    split
    · simp
    · rename_i h
      intro he
      have hl : I.species (I.ghostLeaf t) = s.val := Node.tip.inj he
      exact h (hl.symm ▸ s.property)
  | original v =>
    simp only [head, reduceCtorEq, iff_false]
    unfold target
    split
    · unfold leafTarget
      split
      · simp
      · rename_i h
        intro he
        have hl : I.species v = s.val := Node.tip.inj he
        exact h (hl.symm ▸ s.property)
    · simp

theorem indegree_tip (s : S) : I.indegree (.tip s) = 1 := by
  by_cases h : 2 ≤ I.multiplicity s
  · exact I.indegree_tip_repeated ⟨s, h⟩
  · have hh := I.indegree_target s
    simpa [leafTarget, h, I.single_multiplicity s h] using hh

/-- The sum of the actual indegree excesses of all hybrid vertices. The degree
    theorems show that precisely these `joint` vertices have indegree at least two. -/
def graphReticulation : ℕ := ∑ s : I.Repeated, (I.indegree (.joint s) - 1)

theorem graph_reticulation_eq : I.graphReticulation = I.reticulation := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun s : S => 2 ≤ I.multiplicity s) (fun s => I.multiplicity s - 1)
  have hz : (∑ s : {s : S // ¬ 2 ≤ I.multiplicity s}, (I.multiplicity s.val - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [I.single_multiplicity s.val s.property]
  rw [hz, add_zero] at hsplit
  simpa [graphReticulation, reticulation, I.indegree_joint] using hsplit

theorem graph_reticulation_exact : I.graphReticulation =
    Fintype.card I.Leaf + Fintype.card I.Transfer - Fintype.card S := by
  rw [I.graph_reticulation_eq, I.reticulation_exact]

def childArc {u : V} (v : I.Child u) : Arc I :=
  if h : I.crossed v.val = true then .ghost ⟨v.val, h⟩ else .original v.val

theorem childArc_tail {u : I.Inner} (v : I.Child u.val) : I.tail (I.childArc v) = .inner u := by
  unfold childArc
  split
  · simp [tail, v.property.2]
  · rename_i hc
    have hcf : I.crossed v.val = false := by cases hh : I.crossed v.val <;> simp_all
    exact (I.attachment_inner v.val u).mpr ⟨v.property.1, hcf, v.property.2⟩

def outgoingInnerEquiv (u : I.Inner) : I.Child u.val ≃ {a : Arc I // I.tail a = .inner u} :=
  Equiv.ofBijective
    (fun v => ⟨I.childArc v, I.childArc_tail v⟩)
    (by
      constructor
      · intro v w h
        have he := congrArg Subtype.val h
        apply Subtype.ext
        unfold childArc at he
        split at he <;> split at he <;> simp_all
      · rintro ⟨a, ha⟩
        cases a with
        | stem => simp [tail] at ha
        | terminal s => simp [tail] at ha
        | original v =>
          obtain ⟨hr, hc, hp⟩ := (I.attachment_inner v u).mp ha
          exact ⟨⟨v, hr, hp⟩, by simp [childArc, hc]⟩
        | ghost t =>
          have hp : I.parent t.val = u.val := by
            have hsub := Node.inner.inj ha
            exact congrArg Subtype.val hsub
          exact ⟨⟨t.val, I.transferred_ne_root t.property, hp⟩, by simp [childArc, t.property]⟩)

theorem outdegree_inner (u : I.Inner) :
    I.outdegree (.inner u) = ((univ : Finset V).filter fun v => v ≠ I.root ∧ I.parent v = u.val).card := by
  rw [outdegree, ← Fintype.card_congr (I.outgoingInnerEquiv u)]
  simp [Child, Fintype.card_subtype]

theorem inner_branches (u : I.Inner) : 2 ≤ I.outdegree (.inner u) := by
  rw [I.outdegree_inner]
  exact I.branching u.val u.property

theorem crown_branches (H : I.Observed) : 2 ≤ I.outdegree .crown := by
  obtain ⟨v, hv⟩ := H.nonzero
  let f : Bool → {a : Arc I // I.tail a = .crown} := fun b =>
    if b then ⟨.original v, (I.attachment_crown v).mpr (Or.inr hv)⟩
    else ⟨.original I.root, (I.attachment_crown I.root).mpr (Or.inl rfl)⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals
      have he := congrArg Subtype.val h
      simp [f] at he
      exact False.elim (I.transferred_ne_root hv (by simpa [eq_comm] using he))
  have hc := Fintype.card_le_of_injective f hf
  simpa [outdegree] using hc

theorem nonroot_positive (v : Node I) (h : v ≠ .plant) : 0 < I.indegree v := by
  cases v with
  | plant => exact False.elim (h rfl)
  | crown => simp [I.indegree_crown]
  | inner u => simp [I.indegree_inner]
  | joint s => rw [I.indegree_joint]; exact I.multiplicity_positive s.val
  | tip s => simp [I.indegree_tip]

theorem plant_reaches (v : Node I) : I.Reach .plant v := by
  have aux : ∀ n, ∀ v : Node I, I.rank v = n → I.Reach .plant v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hp : v = .plant
      · subst v
        exact Relation.ReflTransGen.refl
      · have hc := I.nonroot_positive v hp
        obtain ⟨a⟩ := (Fintype.card_pos_iff.mp hc)
        have hr : I.rank (I.tail a.val) < n := by
          have hh := I.arc_rank a.val
          rw [a.property, hv] at hh
          exact hh
        have ht := ih (I.rank (I.tail a.val)) hr (I.tail a.val) rfl
        exact ht.tail ⟨a.val, rfl, a.property⟩
  exact aux (I.rank v) v rfl

structure NetworkValid : Prop where
  species_count : 2 ≤ Fintype.card S
  acyclic : ∀ v, ¬ Relation.TransGen I.Edge v v
  reachable : ∀ v, I.Reach .plant v
  planted_in : I.indegree .plant = 0
  planted_out : I.outdegree .plant = 1
  crown_in : I.indegree .crown = 1
  crown_out : 2 ≤ I.outdegree .crown
  inner_in : ∀ v : I.Inner, I.indegree (.inner v) = 1
  inner_out : ∀ v : I.Inner, 2 ≤ I.outdegree (.inner v)
  joint_in : ∀ s : I.Repeated, 2 ≤ I.indegree (.joint s)
  joint_out : ∀ s : I.Repeated, I.outdegree (.joint s) = 1
  tip_in : ∀ s, I.indegree (.tip s) = 1
  tip_out : ∀ s, I.outdegree (.tip s) = 0

theorem network_valid (H : I.Observed) : I.NetworkValid :=
  { species_count := I.observed_species_count H
    acyclic := I.no_cycle
    reachable := I.plant_reaches
    planted_in := I.indegree_plant
    planted_out := I.outdegree_plant
    crown_in := I.indegree_crown
    crown_out := I.crown_branches H
    inner_in := I.indegree_inner
    inner_out := I.inner_branches
    joint_in := fun s => by rw [I.indegree_joint]; exact s.property
    joint_out := I.outdegree_joint
    tip_in := I.indegree_tip
    tip_out := I.outdegree_tip }

end
end GhostTransfer
