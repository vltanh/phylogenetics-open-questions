module

public import AllLevelsAPX.Rank

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {a b p q x u v : ℕ} {S : Arcs}

theorem anc_unique {g : Graph} (rt : rooted g) (ab : g.anc a b) (ba : g.anc b a) : a = b := by
  rcases ab.cases_head with eq|⟨c, ac, cb⟩
  · exact eq
  · have lt := height_step rt ac
    exact False.elim ((height_mono (cb.trans ba)).not_gt lt)

theorem Switching.edge (sw : Switching N S) (h : (u,v) ∈ S) : N.toGraph.rel u v :=
  List.mem_toFinset.mp (sw.1 h)

theorem Switching.path (sw : Switching N S) (h : reaches S u v) : N.toGraph.anc u v :=
  Relation.ReflTransGen.mono (fun _ _ he => sw.edge he) _ _ h

theorem Switching.parent (sw : Switching N S) (hv : v ∈ N.V) (ne : v ≠ N.root) :
    ∃ u, (u,v) ∈ S := by
  obtain ⟨⟨u,w⟩, hw⟩ := card_pos.mp (show 0 < (S.filter fun e => e.2 = v).card by
    rw [sw.2 _ hv ne]; decide)
  obtain ⟨mem, eq⟩ := mem_filter.mp hw
  change w = v at eq
  subst w
  exact ⟨u, mem⟩

theorem Switching.total {v : ℕ} (sw : Switching N S) (rt : rooted N.toGraph) (hv : v ∈ N.V) :
    reaches S N.root v := by
  by_cases r : v = N.root
  · subst v; exact .refl
  obtain ⟨u, hu⟩ := sw.parent hv r
  have mem : u ∈ N.V := (rt.2.2.2.1 _ (sw.edge hu)).1
  exact (Switching.total sw rt mem).tail hu
termination_by height N.toGraph v
decreasing_by exact height_step rt (sw.edge hu)

theorem Region.enter (R : Region N p a x) {E : ℕ → ℕ → Prop}
    (hE : ∀ i j, E i j → N.toGraph.rel i j)
    (path : Relation.ReflTransGen E u v) (hu : u ∉ R.vertices) (hv : v ∈ R.vertices) :
    Relation.ReflTransGen E u p ∧ Relation.ReflTransGen E p v := by
  induction path with
  | refl => contradiction
  | @tail b c path arc ih =>
    by_cases hb : b ∈ R.vertices
    · exact ⟨(ih hb).1, (ih hb).2.tail arc⟩
    · have eq := R.enters _ _ (hE _ _ arc) hb hv
      subst b
      exact ⟨path, .single arc⟩

theorem Region.keep (R : Region N p a x) (hu : u ∈ R.vertices)
    (path : N.toGraph.anc u v) : v ∈ R.vertices := by
  induction path with
  | refl => exact hu
  | tail _ e ih => exact R.closed _ _ e ih

theorem Region.from_tail (R : Region N p a x) (rt : rooted N.toGraph)
    (hv : v ∈ R.vertices) : N.toGraph.anc p v :=
  (R.enter (fun _ _ e => e) (rt.2.2.2.2.1 v (R.live hv)) R.root hv).2

theorem Region.to_taxon (R : Region N p a x) (rt : rooted N.toGraph) :
    N.toGraph.anc p (N.leaf a) := R.from_tail rt R.inside

theorem Region.greatest (R : Region N p a x)
    (ua : N.toGraph.anc u (N.leaf a)) (ux : N.toGraph.anc u (N.leaf x)) :
    N.toGraph.anc u p :=
  (R.enter (fun _ _ e => e) ua (fun hu => R.away (R.keep hu ux)) R.inside).1

theorem Region.on_switch (R : Region N p a x)
    (rt : rooted N.toGraph) (sw : Switching N S) : reaches S p (N.leaf a) :=
  (R.enter (fun _ _ e => sw.edge e) (sw.total rt (R.live R.inside)) R.root R.inside).2

theorem Region.up_switch (R : Region N p a x) (sw : Switching N S)
    (ua : reaches S u (N.leaf a)) (ux : reaches S u (N.leaf x)) : reaches S u p :=
  (R.enter (fun _ _ e => sw.edge e) ua (fun h => R.away (R.keep h (sw.path ux))) R.inside).1

theorem Region.dominates (R : Region N p a x) (rt : rooted N.toGraph) :
    Dominates N.toGraph p (N.leaf a) := by
  intro u v e va pu
  by_cases hv : v ∈ R.vertices
  · have hu : u ∉ R.vertices := fun h => pu (R.from_tail rt h)
    have eq := R.enters _ _ e hu hv
    subst u
    exact False.elim (pu .refl)
  · exact (R.enter (fun _ _ h => h) va hv R.inside).1

theorem Region.unmarked (R : Region N p a x) (rt : rooted N.toGraph) :
    ¬mark N p a := by
  rintro ⟨q, r, t, pq, qa, qt, tr, pr, rp⟩
  have hq : q ∈ R.vertices := by
    by_contra nq
    have qp := (R.enter (fun _ _ e => e) qa nq R.inside).1
    exact (height_mono qp).not_gt (height_step rt pq)
  by_cases hr : r ∈ R.vertices
  · exact pr (R.from_tail rt hr)
  · exact rp (R.enter (fun _ _ e => e) tr hr (R.keep hq qt)).1

end AllLevelsAPX
