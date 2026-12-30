module

public import AllLevelsAPX.Frame
public import AllLevelsAPX.Optimum

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N W : Network} {k n m a b i : ℕ} {f : ℕ → ℕ} {C : Finset ℕ}

theorem block_up (sub : W.V ⊆ N.V) (arcs : W.arcs ⊆ N.arcs) (hb : block W.toGraph C) :
    block N.toGraph C := by
  have conn (D : Finset ℕ) (hc : connectedOn W.toGraph D) : connectedOn N.toGraph D := by
    intro u hu v hv
    exact Relation.ReflTransGen.mono
      (r := fun x y => x ∈ D ∧ y ∈ D ∧ (W.toGraph.rel x y ∨ W.toGraph.rel y x))
      (fun _ _ h => ⟨h.1,h.2.1,Or.imp (fun e => arcs e) (fun e => arcs e) h.2.2⟩)
      _ _ (hc u hu v hv)
  exact ⟨hb.1,hb.2.1.trans sub,conn C hb.2.2.1,fun v hv => conn _ (hb.2.2.2 v hv)⟩

theorem ancestor_step (rt : rooted N.toGraph) (e : N.toGraph.rel a b)
    (h : b ∈ ancestors N m f) : a ∈ ancestors N m f := by
  obtain ⟨_,i,hi,hit⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(rt.2.2.2.1 _ e).1,i,hi,.head e hit⟩

theorem trimmed_tip (valid : Valid N n k) (hf : restrictedInjection k n f)
    (hi : i < (markerSides k).length) : N.leaf (f i) ∈ ancestors N (markerSides k).length f :=
  mem_filter.mpr ⟨(label_tip valid (hf.2 i hi)).1,i,hi,.refl⟩

theorem trim_rel (h : b ∈ ancestors N m f) (e : N.toGraph.rel a b) :
    (trim N m f).toGraph.rel a b := List.mem_filter.mpr ⟨e,decide_eq_true h⟩

theorem trim_path (rt : rooted N.toGraph) (path : N.toGraph.anc a b)
    (h : b ∈ ancestors N m f) : (trim N m f).toGraph.anc a b := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact (ih (ancestor_step rt e h)).tail (trim_rel h e)

theorem trim_parent (h : a ∈ ancestors N m f) :
    (trim N m f).toGraph.indeg a = N.toGraph.indeg a := by
  unfold Graph.indeg
  simp only [trim,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  by_cases eq : e.2 = a
  · simp [eq,h]
  · simp [eq]

theorem trim_children (a : ℕ) :
    (trim N m f).toGraph.outdeg a ≤ N.toGraph.outdeg a := by
  unfold Graph.outdeg
  exact (List.filter_sublist.filter _).length_le

theorem trim_stop (rt : rooted N.toGraph) (h : a ∈ ancestors N m f) (none : (trim N m f).toGraph.outdeg a = 0) :
    ∃ i < m, N.leaf (f i) = a := by
  obtain ⟨_,i,hi,path⟩ := mem_filter.mp h
  rcases path.cases_head with eq|⟨b,e,p⟩
  · exact ⟨i,hi,eq.symm⟩
  · have hb : b ∈ ancestors N m f := by
      exact mem_filter.mpr ⟨(rt.2.2.2.1 _ e).2,i,hi,p⟩
    have low := (one_child (trim_rel hb e)).trans (child_count _ _)
    rw [none] at low; contradiction

theorem prune (hk : 1 ≤ k) (valid : Valid N n k) (hf : restrictedInjection k n f) :
    Pruned (trim N (markerSides k).length f) (markerSides k).length k := by
  let m := (markerSides k).length
  let W := trim N m f
  have split := slots hk
  have hr : N.root ∈ ancestors N m f := mem_filter.mpr
    ⟨valid.1.1,_,split.1,valid.1.2.2.2.2.1 _ (label_tip valid (hf.2 _ split.1)).1⟩
  have sub : W.V ⊆ N.V := filter_subset _ _
  have ar : W.arcs ⊆ N.arcs := List.filter_sublist.subset
  have no (v : ℕ) (hv : v ∈ W.V) (zero : W.toGraph.outdeg v = 0) :
      N.toGraph.outdeg v = 0 := by
    obtain ⟨i,hi,eq⟩ := trim_stop valid.1 hv zero
    rw [← eq]; exact (label_tip valid (hf.2 i hi)).2
  refine ⟨hr,(trim_parent hr).trans valid.1.2.1,?_,?_,?_,?_,valid.2.1.filter _,?_,?_,?_,?_⟩
  · have pos : W.toGraph.outdeg N.root ≠ 0 := fun e => by
      have eq := no _ hr e; rw [valid.1.2.2.1] at eq; contradiction
    have limit : W.toGraph.outdeg N.root ≤ 2 := (trim_children _).trans valid.1.2.2.1.le
    change W.toGraph.outdeg N.root = 1 ∨ W.toGraph.outdeg N.root = 2
    omega
  · intro e he
    obtain ⟨edge,keep⟩ := List.mem_filter.mp he
    exact ⟨ancestor_step valid.1 edge (of_decide_eq_true keep),of_decide_eq_true keep⟩
  · exact fun _ hv => trim_path valid.1 (valid.1.2.2.2.2.1 _ (sub hv)) hv
  · exact fun v hv loop => valid.1.2.2.2.2.2 v (sub hv)
      (Relation.TransGen.mono (fun _ _ e => ar e) _ _ loop)
  · intro B hb
    rw [show (B.filter fun v => W.toGraph.indeg v = 2) =
      B.filter (fun v => N.toGraph.indeg v = 2) from
      filter_congr (fun v hv => by rw [show W.toGraph.indeg v = _ from trim_parent (hb.2.1 hv)])]
    exact valid.2.2.2.1 B (block_up sub ar hb)
  · intro i hi j hj eq
    exact hf.1 hi hj (valid.2.2.2.2.1 (mem_range.mpr (hf.2 i (mem_range.mp hi)))
      (mem_range.mpr (hf.2 j (mem_range.mp hj))) eq)
  · ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have p := label_tip valid (hf.2 i (mem_range.mp hi))
      exact mem_filter.mpr ⟨trimmed_tip valid hf (mem_range.mp hi),
        Nat.eq_zero_of_le_zero ((trim_children _).trans p.2.le)⟩
    · intro h
      obtain ⟨hv,z⟩ := mem_filter.mp h
      obtain ⟨i,hi,e⟩ := trim_stop valid.1 hv z
      exact mem_image.mpr ⟨i,mem_range.mpr hi,e⟩
  · intro v hv ne
    have p : W.toGraph.indeg v = N.toGraph.indeg v := trim_parent hv
    have q : W.toGraph.outdeg v ≤ N.toGraph.outdeg v := trim_children _
    rw [p]
    rcases valid.2.2.2.2.2.2 _ (sub hv) ne with h|h
    · refine Or.inl ⟨h.1,q.trans ?_⟩
      rcases h.2 with e|e <;> omega
    · refine Or.inr ⟨h.1,?_⟩
      have nzero : W.toGraph.outdeg v ≠ 0 := fun eq => by
        have := no v hv eq;rw [h.2] at this;contradiction
      change W.toGraph.outdeg v = 1
      have := h.2
      omega

end AllLevelsAPX
