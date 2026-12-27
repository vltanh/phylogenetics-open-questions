import GhostTransfer.Construction

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

private theorem fibre_one {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (a : A) (b : B)
    (h : ∀ x, f x = b ↔ x = a) : Fintype.card {x : A // f x = b} = 1 := by
  classical
  letI : Unique {x : A // f x = b} :=
    { default := ⟨a, (h a).mpr rfl⟩
      uniq := by
        intro x
        apply Subtype.ext
        exact (h x.val).mp x.property }
  exact Fintype.card_unique

private theorem fibre_zero {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (b : B)
    (h : ∀ x, f x ≠ b) : Fintype.card {x : A // f x = b} = 0 := by
  classical
  letI : IsEmpty {x : A // f x = b} := ⟨fun x => h x.val x.property⟩
  exact Fintype.card_eq_zero

theorem indegree_plant : (indegree I) .plant = 0 := by
  unfold indegree
  apply fibre_zero (head I)
  intro a
  cases a <;> simp [head]

theorem outdegree_plant : (outdegree I) .plant = 1 := by
  unfold outdegree
  apply fibre_one (tail I) .stem
  intro a
  cases a <;> simp [tail]

theorem indegree_crown : (indegree I) .crown = 1 := by
  unfold indegree
  apply fibre_one (head I) .stem
  intro a
  cases a <;> simp [head]

theorem indegree_inner (v : (Inner I)) : (indegree I) (.inner v) = 1 := by
  unfold indegree
  apply fibre_one (head I) (.original v.val)
  intro a
  cases a <;> simp [head]

theorem outdegree_tip (s : S) : (outdegree I) (.tip s) = 0 := by
  unfold outdegree
  apply fibre_zero (tail I)
  intro a
  cases a <;> simp [tail]

theorem outdegree_joint (s : (Repeated I)) : (outdegree I) (.joint s) = 1 := by
  unfold outdegree
  apply fibre_one (tail I) (.terminal s)
  intro a
  cases a <;> simp [tail]

def incomingTargetEquiv (s : S) : (Copies I) s ≃ {a : Arc I // (head I) a = (leafTarget I) s} :=
  Equiv.ofBijective
    (fun o => ⟨(occurrenceArc I) o.val, by rw [(occurrence_head I), o.property]⟩)
    (by
      constructor
      · intro o p h
        apply Subtype.ext
        exact (occurrenceArc_injective I) (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        cases a with
        | stem => exact False.elim ((leafTarget_ne_crown I) s ha.symm)
        | original v =>
          by_cases hv : I.event v = .leaf
          · have hl : I.species v = s := (leafTarget_injective I) (by simpa [head, target, hv] using ha)
            exact ⟨⟨.inl ⟨v, hv⟩, hl⟩, rfl⟩
          · have hh : (leafTarget I) s = .inner ⟨v, hv⟩ := by simpa [head, target, hv] using ha.symm
            exact False.elim ((leafTarget_ne_inner I) s ⟨v, hv⟩ hh)
        | ghost t =>
          have hl : I.species ((ghostLeaf I) t) = s := (leafTarget_injective I) ha
          exact ⟨⟨.inr t, hl⟩, rfl⟩
        | terminal t =>
          simp only [head, leafTarget] at ha
          split at ha
          · contradiction
          · rename_i hs
            have ht : t.val = s := Node.tip.inj ha
            exact False.elim (hs (ht ▸ t.property)))

theorem indegree_target (s : S) : (indegree I) ((leafTarget I) s) = (multiplicity I) s := by
  rw [indegree, ← Fintype.card_congr ((incomingTargetEquiv I) s), (copies_card I)]

theorem indegree_joint (s : (Repeated I)) : (indegree I) (.joint s) = (multiplicity I) s.val := by
  simpa [leafTarget, s.property] using (indegree_target I) s.val

theorem indegree_tip_repeated (s : (Repeated I)) : (indegree I) (.tip s.val) = 1 := by
  unfold indegree
  apply fibre_one (head I) (.terminal s)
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
      have hl : I.species ((ghostLeaf I) t) = s.val := Node.tip.inj he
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

theorem indegree_tip (s : S) : (indegree I) (.tip s) = 1 := by
  by_cases h : 2 ≤ (multiplicity I) s
  · exact (indegree_tip_repeated I) ⟨s, h⟩
  · have hh := (indegree_target I) s
    simpa [leafTarget, h, (single_multiplicity I) s h] using hh

/-- The sum of the actual indegree excesses of all hybrid vertices. The degree
    theorems show that precisely these `joint` vertices have indegree at least two. -/
def graphReticulation : ℕ := ∑ s : (Repeated I), ((indegree I) (.joint s) - 1)

theorem graph_reticulation_eq : (graphReticulation I) = (reticulation I) := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun s : S => 2 ≤ (multiplicity I) s) (fun s => (multiplicity I) s - 1)
  have hz : (∑ s : {s : S // ¬ 2 ≤ (multiplicity I) s}, ((multiplicity I) s.val - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [(single_multiplicity I) s.val s.property, Nat.sub_self]
  rw [hz, add_zero] at hsplit
  simpa [graphReticulation, reticulation, (indegree_joint I)] using hsplit

theorem graph_reticulation_exact : (graphReticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  rw [(graph_reticulation_eq I), (reticulation_exact I)]

def childArc {u : V} (v : (Child I) u) : Arc I :=
  if h : I.crossed v.val = true then .ghost ⟨v.val, h⟩ else .original v.val

theorem childArc_tail {u : (Inner I)} (v : (Child I) u.val) : (tail I) ((childArc I) v) = .inner u := by
  unfold childArc
  split
  · simp [tail, v.property.2]
  · rename_i hc
    have hcf : I.crossed v.val = false := by cases hh : I.crossed v.val <;> simp_all
    exact ((attachment_inner I) v.val u).mpr ⟨v.property.1, hcf, v.property.2⟩

def outgoingInnerEquiv (u : (Inner I)) : (Child I) u.val ≃ {a : Arc I // (tail I) a = .inner u} :=
  Equiv.ofBijective
    (fun v => ⟨(childArc I) v, (childArc_tail I) v⟩)
    (by
      constructor
      · intro v w h
        have he := congrArg Subtype.val h
        apply Subtype.ext
        change (childArc I) v = (childArc I) w at he
        unfold childArc at he
        split at he <;> split at he <;> simp_all
      · rintro ⟨a, ha⟩
        cases a with
        | stem => simp [tail] at ha
        | terminal s => simp [tail] at ha
        | original v =>
          obtain ⟨hr, hc, hp⟩ := ((attachment_inner I) v u).mp ha
          exact ⟨⟨v, hr, hp⟩, by simp [childArc, hc]⟩
        | ghost t =>
          have hp : I.parent t.val = u.val := by
            have hsub := Node.inner.inj ha
            exact congrArg Subtype.val hsub
          exact ⟨⟨t.val, (transferred_ne_root I) t.property, hp⟩, by simp [childArc, t.property]⟩)

theorem outdegree_inner (u : (Inner I)) :
    (outdegree I) (.inner u) = ((univ : Finset V).filter fun v => v ≠ I.root ∧ I.parent v = u.val).card := by
  rw [outdegree, ← Fintype.card_congr ((outgoingInnerEquiv I) u)]
  simp [Child, Fintype.card_subtype]

theorem inner_branches (u : (Inner I)) : 2 ≤ (outdegree I) (.inner u) := by
  rw [(outdegree_inner I)]
  exact I.branching u.val u.property

theorem crown_branches (H : (Observed I)) : 2 ≤ (outdegree I) .crown := by
  obtain ⟨v, hv⟩ := H.nonzero
  let f : Bool → {a : Arc I // (tail I) a = .crown} := fun b =>
    if b then ⟨.original v, ((attachment_crown I) v).mpr (Or.inr hv)⟩
    else ⟨.original I.root, ((attachment_crown I) I.root).mpr (Or.inl rfl)⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals
      have he := congrArg Subtype.val h
      simp [f] at he
      exact False.elim ((transferred_ne_root I) hv (by simpa [eq_comm] using he))
  have hc := Fintype.card_le_of_injective f hf
  simpa [outdegree] using hc

theorem nonroot_positive (v : Node I) (h : v ≠ .plant) : 0 < (indegree I) v := by
  cases v with
  | plant => exact False.elim (h rfl)
  | crown => simp [(indegree_crown I)]
  | inner u => simp [(indegree_inner I)]
  | joint s => rw [(indegree_joint I)]; exact (multiplicity_positive I) s.val
  | tip s => simp [(indegree_tip I)]

theorem plant_reaches (v : Node I) : (Reach I) .plant v := by
  have aux : ∀ n, ∀ v : Node I, (rank I) v = n → (Reach I) .plant v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases hp : v = .plant
      · subst v
        exact Relation.ReflTransGen.refl
      · have hc := (nonroot_positive I) v hp
        obtain ⟨a⟩ := (Fintype.card_pos_iff.mp hc)
        have hr : (rank I) ((tail I) a.val) < n := by
          have hh := (arc_rank I) a.val
          rw [a.property, hv] at hh
          exact hh
        have ht := ih ((rank I) ((tail I) a.val)) hr ((tail I) a.val) rfl
        exact ht.tail ⟨a.val, rfl, a.property⟩
  exact aux ((rank I) v) v rfl

structure NetworkValid : Prop where
  species_count : 2 ≤ Fintype.card S
  acyclic : ∀ v, ¬ Relation.TransGen (Edge I) v v
  reachable : ∀ v, (Reach I) .plant v
  planted_in : (indegree I) .plant = 0
  planted_out : (outdegree I) .plant = 1
  crown_in : (indegree I) .crown = 1
  crown_out : 2 ≤ (outdegree I) .crown
  inner_in : ∀ v : (Inner I), (indegree I) (.inner v) = 1
  inner_out : ∀ v : (Inner I), 2 ≤ (outdegree I) (.inner v)
  joint_in : ∀ s : (Repeated I), 2 ≤ (indegree I) (.joint s)
  joint_out : ∀ s : (Repeated I), (outdegree I) (.joint s) = 1
  tip_in : ∀ s, (indegree I) (.tip s) = 1
  tip_out : ∀ s, (outdegree I) (.tip s) = 0

theorem network_valid (H : (Observed I)) : (NetworkValid I) :=
  { species_count := (observed_species_count I) H
    acyclic := (no_cycle I)
    reachable := (plant_reaches I)
    planted_in := (indegree_plant I)
    planted_out := (outdegree_plant I)
    crown_in := (indegree_crown I)
    crown_out := (crown_branches I) H
    inner_in := (indegree_inner I)
    inner_out := (inner_branches I)
    joint_in := fun s => by rw [(indegree_joint I)]; exact s.property
    joint_out := (outdegree_joint I)
    tip_in := (indegree_tip I)
    tip_out := (outdegree_tip I) }

end
end GhostTransfer
