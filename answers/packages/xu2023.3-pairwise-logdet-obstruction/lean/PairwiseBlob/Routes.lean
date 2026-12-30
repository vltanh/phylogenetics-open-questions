module

public import PairwiseBlob.RoutesDefs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {V : Type} [DecidableEq V] {G : DAG V}

variable {a b c u v w x y z : V} {P Q : Finset V} {S T : V → Prop}

theorem Walk.src (p : Walk G u v P) : u ∈ P := by
  induction p with
  | base => exact mem_singleton_self _
  | step _ _ ih => exact mem_insert_of_mem ih

theorem Walk.dst (p : Walk G u v P) : v ∈ P := by
  cases p with
  | base => exact mem_singleton_self _
  | step => exact mem_insert_self _ _

theorem Walk.ranks (p : Walk G u v P) (hx : x ∈ P) :
    G.rank u ≤ G.rank x ∧ G.rank x ≤ G.rank v ∧
    (G.rank u = G.rank x → u = x) ∧ (G.rank x = G.rank v → x = v) := by
  induction p generalizing x with
  | base =>
    obtain rfl := mem_singleton.mp hx
    exact ⟨le_rfl, le_rfl, fun _ => rfl, fun _ => rfl⟩
  | @step v w _ q e ih =>
    have hev := G.rises e
    rcases mem_insert.mp hx with rfl | hx
    · have huv := (ih q.dst).1
      exact ⟨by omega, le_rfl, by omega, fun _ => rfl⟩
    · obtain ⟨hu, hv, he, _⟩ := ih hx
      exact ⟨hu, by omega, he, by omega⟩

theorem Walk.le (p : Walk G u v P) : G.rank u ≤ G.rank v :=
  (p.ranks p.dst).1

theorem Walk.lt (p : Walk G u v P) (hn : u ≠ v) : G.rank u < G.rank v :=
  lt_of_le_of_ne p.le fun e => hn ((p.ranks p.dst).2.2.1 e)

theorem Walk.before (p : Walk G u v P) (hx : x ∈ P) (hn : x ≠ v) :
    G.rank x < G.rank v :=
  lt_of_le_of_ne (p.ranks hx).2.1 fun e => hn ((p.ranks hx).2.2.2 e)

theorem Walk.after (p : Walk G u v P) (hx : x ∈ P) (hn : u ≠ x) :
    G.rank u < G.rank x :=
  lt_of_le_of_ne (p.ranks hx).1 fun e => hn ((p.ranks hx).2.2.1 e)

theorem Walk.single (G : DAG V) (e : G.edge u v) : Walk G u v {v,u} :=
  (Walk.base _).step e

theorem Walk.append (p : Walk G u v P) (q : Walk G v w Q) : Walk G u w (P ∪ Q) := by
  induction q with
  | base => simpa [p.dst] using p
  | step _ e ih => simpa using ih.step e

theorem Walk.split (p : Walk G u v P) (hx : x ∈ P) :
    ∃ L R, Walk G u x L ∧ Walk G x v R ∧ L ⊆ P ∧ R ⊆ P := by
  induction p with
  | base =>
    obtain rfl := mem_singleton.mp hx
    exact ⟨_, _, .base _, .base _, Subset.rfl, Subset.rfl⟩
  | step q e ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨_, _, q.step e, .base _, Subset.rfl,
        singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    obtain ⟨L, R, pl, pr, hl, hr⟩ := ih hx
    exact ⟨_, _, pl, pr.step e, hl.trans (subset_insert _ _), insert_subset_insert _ hr⟩

theorem Walk.previous (p : Walk G u v P) (hx : x ∈ P) (hn : x ≠ u) :
    ∃ y ∈ P, G.edge y x := by
  induction p with
  | base => exact (hn (mem_singleton.mp hx)).elim
  | @step v w _ q e ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨_, mem_insert_of_mem q.dst, e⟩
    obtain ⟨y, hy, he⟩ := ih hx
    exact ⟨_, mem_insert_of_mem hy, he⟩

theorem Walk.first (p : Walk G u v P) (hn : u ≠ v) :
    ∃ w, G.edge u w ∧ Reaches G w v := by
  induction p with
  | base => exact (hn rfl).elim
  | @step v w _ q e ih =>
    by_cases h : u = v
    · subst v
      exact ⟨_, e, _, .base _⟩
    obtain ⟨y, hy, _, py⟩ := ih h
    exact ⟨y, hy, _, py.step e⟩

theorem Reaches.refl (G : DAG V) (x : V) : Reaches G x x := ⟨_, .base _⟩

theorem Reaches.single (e : G.edge x y) : Reaches G x y := ⟨_, .single G e⟩

theorem Reaches.trans (p : Reaches G x y) (q : Reaches G y z) : Reaches G x z := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact ⟨_, p.append q⟩

theorem Reaches.lt (p : Reaches G x y) (h : x ≠ y) : G.rank x < G.rank y :=
  p.choose_spec.lt h

theorem Reaches.le (p : Reaches G x y) : G.rank x ≤ G.rank y := p.choose_spec.le

theorem Reaches.first (p : Reaches G x y) (h : x ≠ y) :
    ∃ z, G.edge x z ∧ Reaches G z y := p.choose_spec.first h

theorem Walk.prefix_path (p : Walk G u v P) (h : x ∈ P) : Reaches G u x := by
  obtain ⟨_, _, pl, _⟩ := p.split h
  exact ⟨_, pl⟩

theorem Walk.suffix_path (p : Walk G u v P) (h : x ∈ P) : Reaches G x v := by
  obtain ⟨_, _, _, pr, _⟩ := p.split h
  exact ⟨_, pr⟩

theorem Route.dst (p : Route G S v P) : v ∈ P := by
  obtain ⟨_, _, p⟩ := p
  exact p.dst

theorem Route.step (p : Route G S u P) (e : G.edge u v) : Route G S v (insert v P) := by
  obtain ⟨w, hw, p⟩ := p
  exact ⟨w, hw, p.step e⟩

theorem Route.append (p : Route G S u P) (q : Walk G u v Q) : Route G S v (P ∪ Q) := by
  obtain ⟨w, hw, p⟩ := p
  exact ⟨w, hw, p.append q⟩

end PairwiseBlob.Network
