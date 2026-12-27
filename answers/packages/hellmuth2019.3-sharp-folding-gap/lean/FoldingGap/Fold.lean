import FoldingGap.Witness
namespace FoldingGap

namespace FVertex

lemma site_distinct {k : ℕ} (s : Species k) : site false s ≠ site true s := by
  cases s with
  | inl s => fin_cases s <;> simp [site]
  | inr j => simp [site]


end FVertex

set_option maxHeartbeats 3000000 in
theorem folded_adjacency (k : ℕ) (u v : FVertex k) :
    Arc (folded k) u v ↔ u ∈ FVertex.parents v := by
  cases u <;> cases v
  all_goals first | cases_type* Bool | skip
  all_goals first | cases_type* Species | skip
  all_goals simp only [Arc, folded, FVertex.children, FVertex.parents, FVertex.site,
    FVertex.next, List.mem_cons, List.not_mem_nil, if_true, if_false, Bool.false_eq_true]
  all_goals first | split_ifs | skip
  all_goals simp_all [aTaxon, bTaxon, cTaxon, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> (try omega)
  all_goals try { subst k; exact Fin.elim0 (by assumption) }

private theorem next_rank (k : ℕ) (i : Bool) (j : ℕ) :
    FVertex.rank (FVertex.next (k := k) i j) = min (j + 2) (k + 2) := by
  unfold FVertex.next
  split_ifs <;> simp [FVertex.rank, *] <;> omega

theorem folded_increases (k : ℕ) (u v : FVertex k)
    (h : Arc (folded k) u v) : FVertex.rank u < FVertex.rank v := by
  cases u with
  | root =>
    simp [Arc, folded, FVertex.children] at h
    subst v
    simp [FVertex.rank]
  | dup =>
    simp [Arc, folded, FVertex.children] at h
    rcases h with rfl | rfl
    · change 1 < FVertex.rank (FVertex.next (k := k) false 0)
      rw [next_rank]
      omega
    · change 1 < FVertex.rank (FVertex.next (k := k) true 0)
      rw [next_rank]
      omega
  | stem i j =>
    simp [Arc, folded, FVertex.children] at h
    rcases h with rfl | rfl
    · simp only [FVertex.rank]
      have hj := j.isLt
      omega
    · change j.val + 2 < FVertex.rank (FVertex.next (k := k) i (j.val+1))
      rw [next_rank]
      have hj := j.isLt
      omega
  | crown i =>
    cases i <;> simp [Arc, folded, FVertex.children] at h
    all_goals rcases h with rfl | rfl <;> simp [FVertex.rank]
  | cherry i =>
    cases i <;> simp [Arc, folded, FVertex.children] at h
    all_goals rcases h with rfl | rfl <;> simp [FVertex.rank]
  | hybrid s =>
    simp [Arc, folded, FVertex.children] at h
    subst v
    simp [FVertex.rank]
  | leaf s =>
    simp [Arc, folded, FVertex.children] at h

theorem folded_valid (k : ℕ) : Valid (folded k) := by
  constructor
  · intro v
    cases v <;> simp [folded, FVertex.parents, FVertex.site_distinct]
    all_goals split_ifs <;> simp
  · intro v
    cases v
    all_goals first | cases_type* Bool | skip
    all_goals simp [folded, FVertex.children, FVertex.next, aTaxon, bTaxon, cTaxon]
    all_goals split_ifs <;> simp
  · exact folded_adjacency k
  · exact folded_increases k
  · rfl
  · rfl
  · rfl
  · simp [folded,FVertex.children]
  · intro s t h; cases h; rfl
  · intro s; rfl
  · intro s; rfl
  · intro v
    cases v
    all_goals first | cases_type* Bool | skip
    all_goals simp [folded, FVertex.parents, FVertex.children]
    all_goals split_ifs <;> simp

theorem folded_binary (k : ℕ) : Binary (folded k) := by
  intro v
  cases v
  all_goals first | cases_type* Bool | skip
  all_goals simp [folded, FVertex.parents, FVertex.children]
  all_goals split_ifs <;> simp

theorem folded_terminal (k : ℕ) : Terminal (folded k) := by
  intro v hv
  cases v with
  | hybrid s => exact ⟨s,rfl⟩
  | stem i j =>
      simp only [folded,FVertex.parents] at hv
      split_ifs at hv <;> simp at hv
  | crown i =>
      simp only [folded,FVertex.parents] at hv
      split_ifs at hv <;> simp at hv
  | root => simp [folded,FVertex.parents] at hv
  | dup => simp [folded,FVertex.parents] at hv
  | cherry i => simp [folded,FVertex.parents] at hv
  | leaf s => simp [folded,FVertex.parents] at hv

theorem folded_hybrid_count (k : ℕ) : hybridCount (folded k) = k+3 := by
  have hf : (Finset.univ.filter (fun v : FVertex k =>
      2 ≤ ((folded k).parents v).length)) =
      Finset.univ.image (FVertex.hybrid : Species k → FVertex k) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      exists_prop, true_and]
    cases v <;> simp [folded, FVertex.parents]
    all_goals split_ifs <;> simp
  have hi : Function.Injective (FVertex.hybrid : Species k → FVertex k) := by
    intro s t h; cases h; rfl
  rw [hybridCount,hf,Finset.card_image_of_injective _ hi]
  simp [Species,Fintype.card_sum,Nat.add_comm]

lemma folded_hybrid_leaf (k : ℕ) (s : Species k) :
    Reach (folded k) (.hybrid s) (.leaf s) :=
  Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])

lemma folded_triple (k : ℕ) (i : Bool) :
    Realizes (folded k) (triple i) (.crown i) := by
  cases i
  · change Realizes (folded k)
      (.node (.node (.leaf aTaxon) (.leaf bTaxon)) (.leaf cTaxon)) (.crown false)
    refine realizes_node_of_fork (folded_valid k) (x := .cherry false) ?_ (.leaf _) ?_
    · apply realizes_node_of_fork (folded_valid k) (.leaf _) (.leaf _)
      exact ⟨.hybrid aTaxon,.hybrid bTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp [aTaxon,bTaxon],folded_hybrid_leaf k _,folded_hybrid_leaf k _⟩
    · exact ⟨.cherry false,.hybrid cTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp,Relation.ReflTransGen.refl,folded_hybrid_leaf k _⟩
  · change Realizes (folded k)
      (.node (.leaf aTaxon) (.node (.leaf bTaxon) (.leaf cTaxon))) (.crown true)
    refine realizes_node_of_fork (folded_valid k) (y := .cherry true) (.leaf _) ?_ ?_
    · apply realizes_node_of_fork (folded_valid k) (.leaf _) (.leaf _)
      exact ⟨.hybrid bTaxon,.hybrid cTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp [bTaxon,cTaxon],folded_hybrid_leaf k _,folded_hybrid_leaf k _⟩
    · exact ⟨.hybrid aTaxon,.cherry true,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp,folded_hybrid_leaf k _,Relation.ReflTransGen.refl⟩

lemma folded_pad (k : ℕ) (i : Bool) (j : ℕ) :
    Realizes (folded k) (pad (triple i) j) (FVertex.next i j) := by
  by_cases hj : j < k
  · rw [pad, dif_pos hj]
    rw [show FVertex.next (k := k) i j = .stem i ⟨j, hj⟩ by simp [FVertex.next, hj]]
    change Realizes (folded k)
      (.node (.leaf (Sum.inr ⟨j,hj⟩)) (pad (triple i) (j+1))) (.stem i ⟨j,hj⟩)
    apply realizes_node_of_fork (folded_valid k) (.leaf _) (folded_pad k i (j+1))
    refine ⟨.hybrid (Sum.inr ⟨j,hj⟩),FVertex.next i (j+1),
      by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],?_,
      folded_hybrid_leaf k _,Relation.ReflTransGen.refl⟩
    unfold FVertex.next
    split_ifs <;> simp
  · rw [pad,dif_neg hj]
    simpa [FVertex.next,hj] using folded_triple k i
termination_by k-j
decreasing_by omega

theorem folded_reconciliation (k : ℕ) :
    PairReconciles (folded k) (copyTree k false) (copyTree k true) := by
  refine ⟨.root,.dup,FVertex.next false 0,FVertex.next true 0,
    by simp [Arc,folded,FVertex.children],?_,?_,folded_pad k false 0,folded_pad k true 0⟩
  · exact Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])
  · exact Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])

end FoldingGap
