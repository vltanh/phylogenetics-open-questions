module

public import RareLandscape.Defs

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

def rootWalk (T : Tree X V) (v : V) : T.shape.Walk T.root v :=
  (T.isTree.existsUnique_path T.root v).choose

lemma rootWalk_path (T : Tree X V) (v : V) : (rootWalk T v).IsPath :=
  (T.isTree.existsUnique_path T.root v).choose_spec.1

lemma eq_rootWalk (T : Tree X V) (v : V) (p : T.shape.Walk T.root v) (hp : p.IsPath) :
    p = rootWalk T v := (T.isTree.existsUnique_path T.root v).choose_spec.2 p hp

lemma rootWalk_nil (T : Tree X V) : rootWalk T T.root = .nil :=
  (eq_rootWalk _ _ _ .nil).symm

lemma arc_iff (T : Tree X V) (u v : V) : (u,v) ∈ T.arcs ↔
    T.shape.Adj u v ∧ u ∈ (rootWalk T v).support := by
  rw [T.orientation]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨_, rootWalk_path T v, h⟩⟩
  rintro ⟨p,hp,h⟩
  rwa [eq_rootWalk T v p hp] at h

lemma rootWalk_step (T : Tree X V) {u v : V} (h : (u,v) ∈ T.arcs) :
    rootWalk T v = (rootWalk T u).concat ((arc_iff T u v).mp h).1 := by
  obtain ⟨adj, hs⟩ := (arc_iff T u v).mp h
  exact T.isTree.isAcyclic.path_concat (rootWalk_path T u) (rootWalk_path T v) adj hs

lemma rootWalk_step_mem (T : Tree X V) {u v : V} (h : (u,v) ∈ T.arcs) (w : V) :
    w ∈ (rootWalk T v).support ↔ w ∈ (rootWalk T u).support ∨ w = v := by
  simp [rootWalk_step T h,SimpleGraph.Walk.support_concat]

lemma arc_step (T : Tree X V) {u v : V} (h : (u,v) ∈ T.arcs) :
    (rootWalk T v).length = (rootWalk T u).length + 1 := by
  rw [rootWalk_step T h, SimpleGraph.Walk.length_concat]

lemma tree_rank (T : Tree X V) : ∃ r : V → ℕ, ∀ e ∈ T.arcs, r e.1 < r e.2 := by
  refine ⟨fun v => (rootWalk T v).length, ?_⟩
  rintro ⟨u,v⟩ hv
  change (rootWalk T u).length < (rootWalk T v).length
  rw [arc_step T hv]
  exact Nat.lt_succ_self _

lemma arc_parent (T : Tree X V) {u v : V} (h : (u,v) ∈ T.arcs) :
    u = (rootWalk T v).penultimate :=
  T.isTree.isAcyclic.eq_penultimate_of_adj_end (rootWalk_path T v)
    ((arc_iff T u v).mp h).1.symm ((arc_iff T u v).mp h).2

lemma tree_no_parent (T : Tree X V) (u : V) : (u,T.root) ∉ T.arcs := by
  intro h
  have ht := arc_step T h
  simp [rootWalk_nil] at ht

lemma tree_parent (T : Tree X V) (v : V) :
    v ≠ T.root ↔ ∃! u, (u,v) ∈ T.arcs := by
  refine ⟨fun hv => ⟨(rootWalk T v).penultimate, ?_,fun _ => arc_parent T⟩,
    fun ⟨u,h,_⟩ eq => tree_no_parent T u (eq ▸ h)⟩
  apply (arc_iff T _ _).mpr
  exact ⟨SimpleGraph.Walk.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hv.symm),
    (rootWalk T v).getVert_mem_support _⟩

lemma arc_adj (T : Tree X V) {u v : V} (h : T.shape.Adj u v) :
    (u,v) ∈ T.arcs ∨ (v,u) ∈ T.arcs := by
  by_cases hu : u ∈ (rootWalk T v).support
  · exact .inl ((arc_iff T u v).mpr ⟨h,hu⟩)
  · exact .inr ((arc_iff T v u).mpr ⟨h.symm,
      T.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (rootWalk_path T u) (rootWalk_path T v) h hu⟩)

lemma arc_asymm (T : Tree X V) {u v : V} (h : (u,v) ∈ T.arcs) : (v,u) ∉ T.arcs := by
  intro h'
  have := arc_step T h
  have := arc_step T h'
  omega

lemma tree_induction (T : Tree X V) {P : V → Prop}
    (root : P T.root) (step : ∀ u v, (u,v) ∈ T.arcs → P u → P v) (v : V) : P v := by
  obtain ⟨r,hr⟩ := tree_rank T
  induction v using (measure r).wf.induction with
  | h v ih =>
    by_cases hv : v = T.root
    · exact hv.symm ▸ root
    obtain ⟨u,hu,_⟩ := (tree_parent T v).mp hv
    exact step u v hu (ih u (hr (u,v) hu))

lemma tree_flat (T : Tree X V) (η : V → S) (hη : ∀ f ∈ T.arcs, η f.1 = η f.2) :
    ∀ v, η v = η T.root := by
  exact tree_induction T (P := fun v => η v = η T.root) rfl
    fun u v huv ih => (hη (u,v) huv).symm.trans ih

end RareLandscapeProof
