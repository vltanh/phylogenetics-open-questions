import TreeChildDCHardness.Paths

namespace TreeChildDCHardness

variable {n L : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open scoped BigOperators

theorem list_sum_map_add (xs : List α) (f g : α → ℕ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs <;> simp_all <;> omega

theorem list_sum_bound (xs : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (by intro y hy; exact h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

@[simp] theorem cast_list_sum (xs : List α) (f : α → ℕ) :
    ((xs.map f).sum : ℤ) = (xs.map fun x => (f x : ℤ)).sum := by
  induction xs <;> simp_all

theorem coverage_mem (x : Taxon n L) :
    x ∈ nonOutgroupTaxa ↔ x ≠ .outgroup := by
  cases x <;>
    simp [nonOutgroupTaxa, List.mem_ofFn, List.mem_flatten]
  all_goals simp only [Fin.ext_iff]
  all_goals norm_num only [Fin.coe_ofNat_eq_mod]
  all_goals omega

theorem coverage_length :
    (nonOutgroupTaxa (n := n) (L := L)).length = 6+3*L+5*n := by
  simp [nonOutgroupTaxa, List.length_flatten, List.map_ofFn, List.sum_ofFn] <;> ring

theorem coverage_sum {β : Type} [AddCommMonoid β] (f : Taxon n L → β) :
    (nonOutgroupTaxa.map f).sum =
      f (.anchor 0) + ((coverRest (n := n) (L := L)).map f).sum := by
  have h : (Taxon.anchor 0 : Taxon n L) ∈ nonOutgroupTaxa :=
    (coverage_mem _).2 (by simp)
  have hp := (List.perm_cons_erase h).map f
  simpa [coverRest] using hp.sum_eq

theorem coverRest_nonout (x : Taxon n L) (h : x ∈ coverRest) : x ≠ .outgroup := by
  exact (coverage_mem x).1 (List.mem_of_mem_erase h)

theorem coverRest_length : (coverRest (n := n) (L := L)).length + 1 = 6+3*L+5*n := by
  have h := coverage_sum (n := n) (L := L) (fun _ => (1:ℕ))
  simpa [coverage_length, List.map_const', List.sum_replicate, add_comm] using h.symm

theorem coverage_extra_per_vertex (s : Switching n) (j : Fin n) :
    (∑ a : Fin 3, extraDepth (L := L) s (Taxon.portLeaf (L := L) a j)) +
      extraDepth (L := L) s (.side j) + extraDepth (L := L) s (.variable j) ≤ 4 := by
  simp only [Fin.sum_univ_succ]
  cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
    norm_num [extraDepth, portSelected, abArm, h₁, h₂]

theorem coverage_extra_bound (s : Switching n) :
    ((nonOutgroupTaxa (n := n) (L := L)).map (extraDepth (L := L) s)).sum ≤ 4*n := by
  have he : ((nonOutgroupTaxa (n := n) (L := L)).map (extraDepth (L := L) s)).sum =
      ∑ j : Fin n, ((∑ a : Fin 3, extraDepth (L := L) s (Taxon.portLeaf (L := L) a j)) +
        extraDepth (L := L) s (.side j) + extraDepth (L := L) s (.variable j)) := by
    simp only [nonOutgroupTaxa, List.map_append, List.sum_append,
      List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn,
      List.sum_ofFn, Function.comp_def, extraDepth, Finset.sum_add_distrib,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_comm]
  rw [he]
  calc
    _ ≤ ∑ _ : Fin n, 4 := Finset.sum_le_sum (fun j _ => coverage_extra_per_vertex s j)
    _ = 4*n := by simp <;> ring

theorem delta_bound (s : Switching n) (es : List (Label n × Label n)) :
    delta (L := L) s es ≤ errorBound n es.length := by
  have hc := coverage_extra_bound (L := L) s
  have he := list_sum_bound es
    (fun e => extraDepth (L := L) s (taxonOf (L := L) e.1) + extraDepth (L := L) s (taxonOf e.2)) 2
    (by intro e _; have := variable_extra_le_one (L := L) s e.1
        have := variable_extra_le_one (L := L) s e.2; omega)
  simp only [delta, errorBound]
  omega

namespace BTree

theorem map_spine (f : α → β) (ts : List (BTree α)) (z : BTree α) :
    map f (spine ts z) = spine (ts.map (map f)) (map f z) := by
  induction ts <;> simp_all [spine, map]

theorem dc_telescope (t : BTree (List Bool)) :
    dc t = (leafDepthSum t : ℤ) - internalDepthSum t - (rootPath t).length - edges t := by
  induction t with
  | leaf p => simp [dc, leafDepthSum, internalDepthSum, rootPath, edges]
  | fork t u ih₁ ih₂ =>
      simp only [dc, leafDepthSum, internalDepthSum, rootPath, edges,
        Nat.cast_add, Nat.cast_ofNat, ih₁, ih₂]
      ring

theorem rootPath_spine (ts : List (BTree (List Bool))) (z : BTree (List Bool))
    (hz : rootPath z = []) (ht : ∀ t ∈ ts, rootPath t = []) :
    rootPath (spine ts z) = [] := by
  induction ts with
  | nil => simpa [spine] using hz
  | cons t ts ih =>
      simp [spine, rootPath, ht t (by simp),
        ih (by intro u hu; exact ht u (by simp [hu]))]

theorem leafDepth_spine (ts : List (BTree (List Bool))) (z : BTree (List Bool)) :
    leafDepthSum (spine ts z) = (ts.map leafDepthSum).sum + leafDepthSum z := by
  induction ts <;> simp_all [spine, leafDepthSum] <;> omega

theorem internalDepth_spine (ts : List (BTree (List Bool))) (z : BTree (List Bool))
    (hz : rootPath z = []) (ht : ∀ t ∈ ts, rootPath t = []) :
    internalDepthSum (spine ts z) = (ts.map internalDepthSum).sum + internalDepthSum z := by
  induction ts with
  | nil => simp [spine]
  | cons t ts ih =>
      have ht' : ∀ u ∈ ts, rootPath u = [] := by
        intro u hu; exact ht u (by simp [hu])
      simp [spine, internalDepthSum, rootPath, ht t (by simp),
        rootPath_spine ts z hz ht', ih ht', Nat.add_assoc]

end BTree

theorem edge_gadget_root (s : Switching n) (e : Label n × Label n) :
    BTree.rootPath ((edgeGadget (L := L) e).map (leafPath (L := L) s)) = [] := by
  obtain ⟨p,hp⟩ := graph_label_right_path (L := L) s e.1
  obtain ⟨q,hq⟩ := graph_label_right_path (L := L) s e.2
  simp only [edgeGadget, BTree.map, BTree.rootPath]
  rw [hp, hq]
  rfl

theorem cover_gadget_root (s : Switching n) (x : Taxon n L) (hx : x ≠ .outgroup) :
    BTree.rootPath ((coverGadget x).map (leafPath (L := L) s)) = [] := by
  obtain ⟨p,hp⟩ := nonoutgroup_right_path s x hx
  simp only [coverGadget, BTree.map, BTree.rootPath]
  rw [hp]
  rfl

theorem gene_root (s : Switching n) (es : List (Label n × Label n)) :
    BTree.rootPath ((geneTree (L := L) es).map (leafPath (L := L) s)) = [] := by
  unfold geneTree
  rw [BTree.map_spine]
  apply BTree.rootPath_spine
  · exact cover_gadget_root s (.anchor 0) (by simp)
  · intro t ht
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨e,_,rfl⟩ | ⟨x,hx,rfl⟩
    · exact edge_gadget_root s e
    · exact cover_gadget_root s x (coverRest_nonout x hx)

theorem gene_leaf_depth (s : Switching n) (es : List (Label n × Label n)) :
    BTree.leafDepthSum ((geneTree (L := L) es).map (leafPath (L := L) s)) =
      (es.map fun e => (leafPath (L := L) s (taxonOf e.1)).length +
        (leafPath (L := L) s (taxonOf e.2)).length + 1).sum +
      (nonOutgroupTaxa.map fun x : Taxon n L => (leafPath (L := L) s x).length + 1).sum := by
  unfold geneTree
  rw [BTree.map_spine, BTree.leafDepth_spine,
    coverage_sum (fun x : Taxon n L => (leafPath (L := L) s x).length + 1)]
  have ho : leafPath (L := L) s (Taxon.outgroup : Taxon n L) = [false] := rfl
  simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append,
    edgeGadget, coverGadget, BTree.map, BTree.leafDepthSum, ho, List.length_singleton]
  omega

theorem gene_internal_depth (s : Switching n) (es : List (Label n × Label n)) :
    BTree.internalDepthSum ((geneTree (L := L) es).map (leafPath (L := L) s)) =
      (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum := by
  unfold geneTree
  rw [BTree.map_spine]
  rw [BTree.internalDepth_spine]
  · have he : ∀ e : Label n × Label n,
        BTree.internalDepthSum ((edgeGadget (L := L) e).map (leafPath (L := L) s)) =
          lcaDepth (L := L) s e.1 e.2 := by
      intro e
      have hr := edge_gadget_root (L := L) s e
      simp only [edgeGadget, BTree.map, BTree.rootPath] at hr
      simp [edgeGadget, BTree.map, BTree.internalDepthSum, BTree.rootPath,
        hr, lcaDepth]
    have hc : ∀ x : Taxon n L, x ≠ .outgroup →
        BTree.internalDepthSum ((coverGadget x).map (leafPath (L := L) s)) = 0 := by
      intro x hx
      have hr := cover_gadget_root s x hx
      simp only [coverGadget, BTree.map, BTree.rootPath] at hr
      simp [coverGadget, BTree.map, BTree.internalDepthSum, BTree.rootPath, hr]
    simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, he]
    have hz : (coverRest.map fun x : Taxon n L =>
        BTree.internalDepthSum ((coverGadget x).map (leafPath (L := L) s))).sum = 0 := by
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact hc x (coverRest_nonout x hx)
    simp [Function.comp_def, hz, he, hc (.anchor 0) (by simp)]
  · exact cover_gadget_root s (.anchor 0) (by simp)
  · intro t ht
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨e,_,rfl⟩ | ⟨x,hx,rfl⟩
    · exact edge_gadget_root s e
    · exact cover_gadget_root s x (coverRest_nonout x hx)

theorem map_edges (f : α → β) (t : BTree α) : (t.map f).edges = t.edges := by
  induction t <;> simp_all [BTree.map, BTree.edges]

/-- The cost identity is derived from the literal gene tree and the explicit
    root paths proved to occur in the switched network tree. -/
theorem exact_cost_identity (s : Switching n) (es : List (Label n × Label n)) :
    cost (L := L) s es = baseOffset (L := L) es + delta (L := L) s es -
      ((es.map fun e => lcaDepth (L := L) s e.1 e.2).sum : ℕ) := by
  unfold cost
  rw [BTree.dc_telescope, gene_root, gene_leaf_depth, gene_internal_depth, map_edges]
  simp only [leaf_depth_identity]
  have he : (es.map fun e =>
        baseDepth (L := L) (taxonOf (L := L) e.1) + extraDepth (L := L) s (taxonOf e.1) +
        (baseDepth (L := L) (taxonOf e.2) + extraDepth (L := L) s (taxonOf e.2)) + 1).sum =
      (es.map fun e => baseDepth (L := L) (taxonOf (L := L) e.1) + baseDepth (L := L) (taxonOf e.2) + 1).sum +
      (es.map fun e => extraDepth (L := L) s (taxonOf (L := L) e.1) + extraDepth (L := L) s (taxonOf e.2)).sum := by
    rw [← list_sum_map_add]
    congr 1
    apply List.map_congr_left
    intro e _
    omega
  have hc : (nonOutgroupTaxa.map fun x : Taxon n L =>
      baseDepth x + extraDepth (L := L) s x + 1).sum =
      (nonOutgroupTaxa.map fun x : Taxon n L => baseDepth x + 1).sum +
      (nonOutgroupTaxa.map (extraDepth (L := L) s)).sum := by
    rw [← list_sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x _
    omega
  rw [he,hc]
  simp only [baseOffset, delta, Nat.cast_add, List.length_nil, Nat.cast_zero]
  ring

theorem gene_leaves_count (es : List (Label n × Label n)) :
    ((geneTree (L := L) es).leaves).length = 3*es.length+12+6*L+10*n := by
  have h := coverRest_length (n := n) (L := L)
  unfold geneTree
  rw [BTree.leaves_spine]
  simp [Function.comp_def, List.length_flatten, List.map_append, List.map_map, edgeGadget, coverGadget,
    BTree.leaves, List.map_const', List.sum_replicate]
  omega

theorem gene_edges_count (es : List (Label n × Label n)) :
    (geneTree (L := L) es).edges = 6*es.length+22+12*L+20*n := by
  rw [BTree.edges_eq, gene_leaves_count]
  omega

end TreeChildDCHardness
