module

public import FixedTreeParsimony.Paths

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- The lists record only the interior points of each subdivided edge. -/
structure Wiring (t : Tree) (vs : Finset Vertex) (a : Finset Arc)
    (root : Vertex) (lab : Vertex → Option ℕ) where
  atV : Address → Vertex
  w : Edge → List Vertex
  base : atV [] = root
  inj : Set.InjOn atV (addresses t : Set Address)
  node : ∀ u ∈ addresses t, atV u ∈ vs ∧ lab (atV u) = treeLabel t u
  nodup : ∀ e ∈ treeArcs t, (w e).Nodup
  mid : ∀ e ∈ treeArcs t, ∀ v ∈ w e,
    v ∈ vs ∧ lab v = none ∧ ∀ u ∈ addresses t, atV u ≠ v
  unique : ∀ e ∈ treeArcs t, ∀ f ∈ treeArcs t, ∀ v, v ∈ w e → v ∈ w f → e = f
  arcs : ∀ d, d ∈ a ↔ ∃ e ∈ treeArcs t, d ∈ line (atV e.1) (w e ++ [atV e.2])
  cover : ∀ v ∈ vs, (∃ u ∈ addresses t, atV u = v) ∨ ∃ e ∈ treeArcs t, v ∈ w e

variable {t : Tree} {vs : Finset Vertex} {a : Finset Arc}
  {root : Vertex} {lab : Vertex → Option ℕ}

theorem Subdivision.wiring (h : Subdivision t vs a root lab) :
    Nonempty (Wiring t vs a root lab) := by
  obtain ⟨m,p,hr,hi,hn,hed,hd,ha,hc⟩ := h
  have hex (e : Edge) : ∃ w, e ∈ treeArcs t → p e = m e.1 :: (w ++ [m e.2]) := by
    by_cases he : e ∈ treeArcs t
    · obtain ⟨w,hw⟩ := path_line (hed _ he).1
      exact ⟨w, fun _ => hw⟩
    exact ⟨[], fun h => (he h).elim⟩
  choose w hw using hex
  refine ⟨⟨m,w,hr,hi,hn,?_,?_,?_,?_,?_⟩⟩
  · intro e he
    have h := (hed _ he).1.2.2.1
    rw [hw _ he] at h
    exact (List.nodup_append.mp (List.nodup_cons.mp h).2).1
  · intro e he v hv
    exact (hed _ he).2 v (by simp [hw _ he,hv])
  · intro e he f hf v hv hv'
    by_contra hne
    exact disjoint_left.mp (hd _ he _ hf hne)
      (show v ∈ internalVertices (p e) by simp [hw _ he,hv]) (by simp [hw _ hf,hv'])
  · intro d
    constructor
    · intro h
      obtain ⟨e,he,hd⟩ := ha _ h
      exact ⟨e,he,by simpa [hw _ he] using hd⟩
    · rintro ⟨e,he,hd⟩
      have h := (hed _ he).1.2.2.2.2
      rw [hw _ he] at h
      exact line_chain.mp h hd
  · intro v hv
    rcases hc _ hv with h|⟨e,he,hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,he,by simpa [hw _ he] using hv⟩

namespace Wiring

variable (s : Wiring t vs a root lab)

def run (e : Edge) := line (s.atV e.1) (s.w e ++ [s.atV e.2])

include s

theorem run_nodup {e : Edge} (he : e ∈ treeArcs t) :
    (s.atV e.1 :: (s.w e ++ [s.atV e.2])).Nodup := by
  obtain ⟨hx,hy,_⟩ := edge_spec he
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨s.nodup _ he,by simp,?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact (s.mid _ he _ h).2.2 _ hx rfl
    · exact (edge_ne he).1 (s.inj hx hy (List.mem_singleton.mp h))
  · intro v hv u hu h
    exact (s.mid _ he _ hv).2.2 _ hy ((List.mem_singleton.mp hu).symm.trans h.symm)

theorem subdivision : Subdivision t vs a root lab := by
  refine ⟨s.atV,fun e => s.atV e.1 :: (s.w e ++ [s.atV e.2]), s.base,s.inj,s.node,
    ?_,?_,?_,?_⟩
  · intro e he
    exact ⟨line_path (s.run_nodup he) (fun _ hd => (s.arcs _).mpr ⟨e,he,hd⟩),
      fun v hv => s.mid _ he _ (by simpa using hv)⟩
  · intro e he f hf h
    exact disjoint_left.mpr fun v hv hv' =>
      h (s.unique _ he _ hf v (by simpa using hv) (by simpa using hv'))
  · intro d hd
    obtain ⟨e,he,h⟩ := (s.arcs _).mp hd
    exact ⟨e,he,arc_line.mpr h⟩
  · intro v hv
    simpa using s.cover _ hv

theorem owners {e f : Edge} (he : e ∈ treeArcs t) (hf : f ∈ treeArcs t)
    {d c : Arc} (hd : d ∈ s.run e) (hc : c ∈ s.run f) (h : d.2 = c.2) : e = f := by
  have de := (line_nodes hd).2
  have cf := (line_nodes hc).2
  rw [h] at de
  simp only [List.mem_append, List.mem_singleton] at de cf
  rcases de with de|de <;> rcases cf with cf|cf
  · exact s.unique _ he _ hf _ de cf
  · exact ((s.mid _ he _ de).2.2 _ (edge_spec hf).2.1 cf.symm).elim
  · exact ((s.mid _ hf _ cf).2.2 _ (edge_spec he).2.1 de.symm).elim
  · exact edge_unique he hf (s.inj (edge_spec he).2.1 (edge_spec hf).2.1 (de.symm.trans cf))

theorem points {d : Arc} (hd : d ∈ a) : d.1 ∈ vs ∧ d.2 ∈ vs ∧ d.2 ≠ root := by
  obtain ⟨e,he,hd⟩ := (s.arcs _).mp hd
  have h := line_source hd
  have h' := (line_nodes hd).2
  constructor
  · rcases List.mem_cons.mp h with h|h
    · exact h.symm ▸ (s.node _ (edge_spec he).1).1
    · exact (s.mid _ he _ h).1
  rw [← s.base]
  simp only [List.mem_append, List.mem_singleton] at h'
  rcases h' with h'|h'
  · have hm := s.mid _ he _ h'
    exact ⟨hm.1, (hm.2.2 _ (addresses_root _)).symm⟩
  · rw [h']
    exact ⟨(s.node _ (edge_spec he).2.1).1,
      fun h => (edge_ne he).2 (s.inj (edge_spec he).2.1 (addresses_root _) h)⟩

theorem one_in {d c : Arc} (hd : d ∈ a) (hc : c ∈ a) (h : d.2 = c.2) : d = c := by
  obtain ⟨e,he,hd⟩ := (s.arcs _).mp hd
  obtain ⟨f,hf,hc⟩ := (s.arcs _).mp hc
  obtain rfl := s.owners he hf hd hc h
  exact line_unique (s.run_nodup he) hd hc (Or.inr h)

theorem has_in {v : Vertex} (hv : v ∈ vs) (hne : v ≠ root) : ∃ u, (u,v) ∈ a := by
  rcases s.cover _ hv with ⟨u,hu,rfl⟩|⟨e,he,hv⟩
  · obtain ⟨p,hp⟩ := has_parent hu (fun h => hne (h ▸ s.base))
    obtain ⟨z,hz⟩ := line_prev (x := s.atV p) (show s.atV u ∈ s.w (p,u) ++ [s.atV u] by simp)
    exact ⟨z,(s.arcs _).mpr ⟨_,hp,hz⟩⟩
  · obtain ⟨z,hz⟩ := line_prev (x := s.atV e.1) (List.mem_append_left [s.atV e.2] hv)
    exact ⟨z,(s.arcs _).mpr ⟨_,he,hz⟩⟩

theorem one_out {v : Vertex} {e : Edge} (he : e ∈ treeArcs t) (hv : v ∈ s.w e)
    {d : Arc} (hd : d ∈ a) (h : d.1 = v) : d ∈ s.run e := by
  obtain ⟨f,hf,hd⟩ := (s.arcs _).mp hd
  have hh := line_source hd
  rw [h] at hh
  rcases List.mem_cons.mp hh with hh|hh
  · exact ((s.mid _ he _ hv).2.2 _ (edge_spec hf).1 hh.symm).elim
  · rw [s.unique _ he _ hf _ hv hh]
    exact hd

theorem mid_degree {v : Vertex} {e : Edge} (he : e ∈ treeArcs t) (hv : v ∈ s.w e) :
    v ∈ vs ∧ v ≠ root ∧ inDegree a v = 1 ∧ outDegree a v = 1 := by
  have hm := s.mid _ he _ hv
  have hne : v ≠ root := by rw [← s.base]; exact (hm.2.2 _ (addresses_root _)).symm
  obtain ⟨z,hz⟩ := s.has_in hm.1 hne
  obtain ⟨u,hu⟩ := line_next (x := s.atV e.1) (y := s.atV e.2) (List.mem_cons_of_mem _ hv)
  refine ⟨hm.1,hne,card_eq_one.mpr ⟨(z,v),?_⟩,card_eq_one.mpr ⟨(v,u),?_⟩⟩
  · ext d
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => s.one_in h.1 hz h.2,by rintro rfl; exact ⟨hz,rfl⟩⟩
  · ext d
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => line_unique (s.run_nodup he) (s.one_out he hv h.1 h.2) hu (Or.inl h.2),
      by rintro rfl; exact ⟨(s.arcs _).mpr ⟨_,he,hu⟩,rfl⟩⟩

end Wiring

end
end FixedTreeParsimony
