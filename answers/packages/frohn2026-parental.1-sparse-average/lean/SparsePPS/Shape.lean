module

public import SparsePPS.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

lemma leaves_iff : v ∈ leaves N ↔ v ∈ N.vertices ∧ children N v = ∅ := mem_filter

lemma upper_iff : v ∈ upper N ↔ v ∈ N.vertices ∧ ∀ h ∈ hybrids N, ¬ reaches N h v := mem_filter

lemma hybrid_iff : v ∈ hybrids N ↔ v ∈ N.vertices ∧ (parents N v).card = 2 := mem_filter

lemma parents_iff : u ∈ parents N v ↔ u ∈ N.vertices ∧ (u, v) ∈ N.arcs := mem_filter

lemma children_iff : v ∈ children N u ↔ v ∈ N.vertices ∧ (u, v) ∈ N.arcs := mem_filter

lemma reaches.refl (v : ℕ) : reaches N v v := Relation.ReflTransGen.refl

lemma reaches.step (e : (u,v) ∈ N.arcs) : reaches N u v :=
  Relation.ReflTransGen.single e

lemma reaches.trans (h : reaches N u v) (g : reaches N v x) : reaches N u x :=
  Relation.ReflTransGen.trans h g

def down (N : Network) (u : ℕ) : Finset ℕ := N.vertices.filter (reaches N u)

lemma down_iff : v ∈ down N u ↔ v ∈ N.vertices ∧ reaches N u v := mem_filter

namespace Valid

variable (hg : Valid N)
include hg

lemma ends (e : (u,v) ∈ N.arcs) : u ∈ N.vertices ∧ v ∈ N.vertices := hg.2.2.2.1 _ e

lemma no_back (e : (u,v) ∈ N.arcs) : ¬ reaches N v u := by
  intro h
  exact (hg.2.2.2.2.1 _ (hg.ends e).1).2 (Relation.TransGen.head' e h)

lemma parents_mem (e : (u,v) ∈ N.arcs) : u ∈ parents N v :=
  parents_iff.mpr ⟨(hg.ends e).1, e⟩

lemma root_not_hybrid : N.root ∉ hybrids N := by
  intro h
  have := (hybrid_iff.mp h).2
  rw [hg.2.1] at this
  contradiction

lemma not_root (e : (u,v) ∈ N.arcs) : v ≠ N.root := by
  rintro rfl
  exact Nat.ne_of_gt (card_pos.mpr ⟨_, hg.parents_mem e⟩) hg.2.1

lemma root_upper : N.root ∈ upper N := by
  refine upper_iff.mpr ⟨hg.1, fun h hh hp => ?_⟩
  rcases Relation.ReflTransGen.cases_tail hp with he | ⟨a, _, he⟩
  · exact hg.root_not_hybrid (he.symm ▸ hh)
  exact hg.not_root he rfl

lemma leaf_simple (hv : v ∈ leaves N) (hp : reaches N v x) : v = x := by
  rcases Relation.ReflTransGen.cases_head hp with he | ⟨a, he, _⟩
  · exact he
  have ha := children_iff.mpr ⟨(hg.ends he).2, he⟩
  rw [(leaves_iff.mp hv).2] at ha
  contradiction

lemma hybrid_not_leaf (hh : h ∈ hybrids N) : h ∉ leaves N := by
  intro hl
  obtain ⟨hv, hd⟩ := hybrid_iff.mp hh
  have hn : h ≠ N.root := fun he => hg.root_not_hybrid (he ▸ hh)
  have hz := (leaves_iff.mp hl).2
  rcases hg.2.2.2.2.2.1 _ hv hn with h1|h2
  · omega
  simpa [hz] using h2.2

lemma above (hv : v ∈ upper N) (he : (u,v) ∈ N.arcs) : u ∈ upper N :=
  upper_iff.mpr ⟨(hg.ends he).1, fun h hh hp =>
    (upper_iff.mp hv).2 h hh (hp.trans (reaches.step he))⟩

lemma above_hybrid (hh : h ∈ hybrids N) (he : (u,h) ∈ N.arcs) : u ∈ upper N := by
  refine upper_iff.mpr ⟨(hg.ends he).1, fun k hk hp => ?_⟩
  have hn : k ≠ h := fun h' => hg.no_back he (h' ▸ hp)
  exact hg.2.2.2.2.2.2.2 _ hk _ hh hn (hp.trans (reaches.step he))

lemma single (hv : v ∈ N.vertices) (hn : v ≠ N.root) (hh : v ∉ hybrids N) :
    (parents N v).card = 1 := by
  rcases hg.2.2.2.2.2.1 _ hv hn with h|h
  · exact h.1
  exact False.elim (hh (hybrid_iff.mpr ⟨hv, h.1⟩))

lemma singleton (he : (u,v) ∈ N.arcs) (hh : (parents N v).card = 1) : parents N v = {u} := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hh
  have hu := hg.parents_mem he
  rw [ha, mem_singleton] at hu
  exact hu.symm ▸ ha

lemma upper_single (hv : v ∈ upper N) (hn : v ≠ N.root) : (parents N v).card = 1 :=
  hg.single (upper_iff.mp hv).1 hn (fun hh => (upper_iff.mp hv).2 _ hh (reaches.refl _))

lemma after (hh : h ∈ hybrids N) (hp : reaches N h u) (he : (u,v) ∈ N.arcs) :
    parents N v = {u} := by
  refine hg.singleton he (hg.single (hg.ends he).2 (hg.not_root he) fun hv => ?_)
  exact (upper_iff.mp (hg.above_hybrid hv he)).2 _ hh hp

lemma unique_hybrid (hh : h ∈ hybrids N) (ht : t ∈ hybrids N) (hv : reaches N h v)
    (gt : reaches N t v) : t = h := by
  induction hv with
  | refl =>
    by_contra hn
    exact hg.2.2.2.2.2.2.2 _ ht _ hh hn gt
  | @tail u v hp he ih =>
    rcases Relation.ReflTransGen.cases_tail gt with he' | ⟨a, ha, he'⟩
    · subst v
      exact False.elim ((upper_iff.mp (hg.above_hybrid ht he)).2 _ hh hp)
    have ha' := hg.parents_mem he'
    rw [hg.after hh hp he, mem_singleton] at ha'
    exact ih (ha' ▸ ha)

lemma shrinking (he : (u,v) ∈ N.arcs) : (down N v).card < (down N u).card := by
  refine card_lt_card ⟨?_, fun h => ?_⟩
  · intro a ha
    obtain ⟨ha', hp⟩ := down_iff.mp ha
    exact down_iff.mpr ⟨ha', (reaches.step he).trans hp⟩
  exact hg.no_back he (down_iff.mp (h (down_iff.mpr ⟨(hg.ends he).1, reaches.refl u⟩))).2

lemma descend {u : ℕ} (P : ℕ → Prop) (f : ∀ x ∈ leaves N, P x)
    (g : ∀ u v, (u,v) ∈ N.arcs → (parents N v).card = 1 → P v → P u)
    (hu : u ∈ N.vertices) : P u := by
  by_cases h : u ∈ leaves N
  · exact f u h
  obtain ⟨v, hv, hd⟩ := hg.2.2.2.2.2.2.1 _ hu h
  obtain ⟨hv', he⟩ := children_iff.mp hv
  exact g _ _ he hd (descend (u := v) P f g hv')
termination_by (down N u).card
decreasing_by exact hg.shrinking he

end Valid

end SparsePPS
