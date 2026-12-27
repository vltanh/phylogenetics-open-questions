module

public import RareLandscape.TreePath

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

lemma below_iff (T : Tree X V) (v : V) (x : X) :
    IsBelow T v x ↔ v ∈ (rootWalk T (T.leaf x)).support := by
  refine ⟨?_,fun h => ⟨_,rootWalk_path T _,h⟩⟩
  rintro ⟨p,hp,h⟩
  rwa [eq_rootWalk T _ p hp] at h

lemma edge_coloring (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) :
    ∃ C : V → Bool, C T.root = false ∧ C e.1 = false ∧ C e.2 = true ∧
      (∀ f ∈ T.arcs.erase e, C f.1 = C f.2) ∧
      (∀ x, C (T.leaf x) = true ↔ IsBelow T e.2 x) := by
  obtain ⟨a,b⟩ := e
  let C := fun v => decide (b ∈ (rootWalk T v).support)
  have hb : b ≠ T.root := fun h => tree_no_parent T a (h ▸ he)
  have ha : b ∉ (rootWalk T a).support :=
    T.isTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (rootWalk_path T b)
      (rootWalk_path T a) ((arc_iff T a b).mp he).1.symm ((arc_iff T a b).mp he).2
  refine ⟨C, by simp [C,rootWalk_nil,hb], by simp [C,ha],
    by simp [C,SimpleGraph.Walk.end_mem_support], ?_,fun x => ?_⟩
  · rintro ⟨u,v⟩ hf
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp hf
    have h : b ≠ v := by
      intro h
      subst v
      exact hne (Prod.ext ((arc_parent T hf).trans (arc_parent T he).symm) rfl)
    simp [C,rootWalk_step_mem T hf,h]
  · simpa [C] using (below_iff T b x).symm

lemma edge_assignment (T : Tree X V) (e : V × V) (he : e ∈ T.arcs)
    (η : V → S) (hη : ∀ f ∈ T.arcs.erase e, η f.1 = η f.2) (v : V) :
    η v = if e.2 ∈ (rootWalk T v).support then η e.2 else η T.root := by
  obtain ⟨a,b⟩ := e
  refine tree_induction T (P := fun v =>
    η v = if b ∈ (rootWalk T v).support then η b else η T.root) ?_ ?_ v
  · have hb : b ≠ T.root := fun h => tree_no_parent T a (h ▸ he)
    simp [rootWalk_nil,hb]
  · intro u w hw ih
    by_cases h : b = w
    · subst w
      simp [SimpleGraph.Walk.end_mem_support]
    · have eq : η u = η w := hη (u,w) (mem_erase.mpr
        ⟨fun hv => h (congrArg Prod.snd hv.symm),hw⟩)
      simpa [rootWalk_step_mem T hw,h,← eq] using ih

lemma edge_pattern (T : Tree X V) (e : V × V) (he : e ∈ T.arcs)
    (η : V → S) (hη : ∀ f ∈ T.arcs.erase e, η f.1 = η f.2) :
    η T.root = η e.1 ∧ LeafMatch T (EdgePattern T e (η e.1) (η e.2)) η := by
  obtain ⟨a,b⟩ := e
  have ha : b ∉ (rootWalk T a).support :=
    T.isTree.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (rootWalk_path T b)
      (rootWalk_path T a) ((arc_iff T a b).mp he).1.symm ((arc_iff T a b).mp he).2
  have heq : η T.root = η a := by simpa [ha] using (edge_assignment T _ he η hη a).symm
  refine ⟨heq, fun x => ?_⟩
  simpa [EdgePattern,below_iff,heq] using edge_assignment T _ he η hη (T.leaf x)

lemma edge_unique (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) (g h : S) :
    ∃! η : V → S, η T.root = g ∧ η e.1 = g ∧ η e.2 = h ∧
      (∀ f ∈ T.arcs.erase e, η f.1 = η f.2) := by
  obtain ⟨C,hr,ha,hb,hc,_⟩ := edge_coloring T e he
  let η := fun v => if C v then h else g
  have hη (f) (hf : f ∈ T.arcs.erase e) : η f.1 = η f.2 := by simp only [η,hc f hf]
  refine ⟨η,⟨by simp [η,hr],by simp [η,ha],by simp [η,hb],hη⟩, ?_⟩
  rintro ξ ⟨h₁,_,h₂,h₃⟩
  funext v
  rw [edge_assignment T _ he ξ h₃ v, edge_assignment T _ he η hη v]
  simp [η,h₁,h₂,hr,hb]

end RareLandscapeProof
